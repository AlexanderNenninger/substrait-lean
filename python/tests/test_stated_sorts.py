"""Every public path to a writer states each sort key's NULL placement first
(#2539, ruling 289 O1, O2, O5).

The checker writes every plan it hands an engine with its sorts stated
(`Rel.writeSorts`: an open key's placement as the reference reads it,
`NULLS_LAST`, and a clustered key sorted in its direction), and
`sverify.engine.stated_plan` does the same for a plan built by hand before
`sverify.engines.run` or `sverify.engines.plan.to_sql` gives it to a writer.
The writers assert it. Substrait's `SORT_DIRECTION_UNSPECIFIED` carries no
direction, so an open key is an ascending one.
"""

from __future__ import annotations

import copy
import json

import pyarrow as pa
import pytest

from sverify import engine as sv_engine
from sverify.engine import (
    connect,
    put_table,
    run_plan,
    sorts_stated,
    stated_plan,
    substrait_json,
    written_plan,
)
from sverify.engines.plan import to_sql

TABLE = pa.table({"g": [1, 2, 1, 2, 3], "a": [2, None, 0, None, 1]})

#: A `SortRel`, and one above a window.
QUERIES = (
    "SELECT g, a FROM r ORDER BY a",
    "SELECT g, a, row_number() OVER (ORDER BY a) AS n FROM r ORDER BY g, n",
)

#: An open key (as written, and left out as protobuf's JSON leaves the
#: default), and a clustered key.
DIRECTIONS = ("SORT_DIRECTION_UNSPECIFIED", None, "SORT_DIRECTION_CLUSTERED")


def _keys(node: object, parent: str = ""):
    """The keys of a plan's `SortRel`s. A window's or a measure's key must state
    its direction (`parseSortKey`), so only a `SortRel`'s may be open."""
    if isinstance(node, dict):
        if parent == "sort" and isinstance(sorts := node.get("sorts"), list):
            yield from sorts
        for k, v in node.items():
            yield from _keys(v, k)
    elif isinstance(node, list):
        for v in node:
            yield from _keys(v, parent)


def _with(plan: dict, direction: str | None) -> dict:
    """`plan` with each `SortRel`'s ascending, NULLs-last key's direction replaced."""
    out = copy.deepcopy(plan)
    for k in _keys(out):
        if k.get("direction") == "SORT_DIRECTION_ASC_NULLS_LAST":
            if direction is None:
                k.pop("direction")
            else:
                k["direction"] = direction
    return out


@pytest.fixture(scope="module")
def con():
    c = connect()
    put_table(c, "r", TABLE)
    return c


def _stated(con, sql: str) -> dict:
    plan = json.loads(written_plan(substrait_json(con, sql, "portable")))
    assert sorts_stated(plan)
    return plan


@pytest.mark.parametrize("sql", QUERIES)
@pytest.mark.parametrize("direction", DIRECTIONS)
def test_an_unstated_key_is_stated_before_the_writer(con, sql, direction):
    stated = _stated(con, sql)
    open_ = _with(stated, direction)
    assert not sorts_stated(open_)
    # The checker states it as the reference reads it: the plan the front end wrote.
    assert json.loads(stated_plan(json.dumps(open_))) == stated
    # `writeSorts` is idempotent (`Rel.writeSorts_writeSorts`): a written plan stays.
    assert stated_plan(json.dumps(stated)) == json.dumps(stated)


@pytest.mark.parametrize("sql", QUERIES)
@pytest.mark.parametrize("direction", DIRECTIONS)
@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_run_gives_the_stated_plans_rows(con, sql, direction, engine):
    stated = _stated(con, sql)
    want = run_plan(con, json.dumps(stated), engine)
    got = run_plan(con, json.dumps(_with(stated, direction)), engine)
    assert got.to_pylist() == want.to_pylist()


@pytest.mark.parametrize("sql", QUERIES)
@pytest.mark.parametrize("direction", DIRECTIONS)
@pytest.mark.parametrize("dialect", ["duckdb", "spark"])
def test_to_sql_writes_the_stated_plans_sql(con, sql, direction, dialect):
    stated = _stated(con, sql)
    assert to_sql(_with(stated, direction), dialect) == to_sql(stated, dialect)


def test_a_stated_plan_costs_no_checker_call(con, monkeypatch):
    """O2: where every key states its placement, `stated_plan` and `to_sql`
    pass the plan through without calling the checker."""
    stated = _stated(con, QUERIES[0])

    def refuse(*_a, **_k):
        raise AssertionError("the checker was called")

    monkeypatch.setattr(sv_engine, "run_checker", refuse)
    text = json.dumps(stated)
    assert stated_plan(text) is text
    to_sql(stated, "duckdb")


@pytest.mark.parametrize("direction", DIRECTIONS)
def test_the_sql_writer_asserts_a_stated_key(con, direction):
    """O2: a key that reaches the SQL writer unstated is sverify's bug, an
    internal error that asks for a report."""
    from sverify.sql import to_sql as write

    plan = _with(_stated(con, QUERIES[0]), direction)
    with pytest.raises(AssertionError, match="internal error: the SQL writer"):
        write(plan, "duckdb")


def test_an_unstated_window_key_is_refused(con):
    """A window's key must state its direction (`parseSortKey`), as before:
    the checker refuses the plan, so no writer sees it."""
    from sverify.errors import UnsupportedError

    text = json.dumps(_stated(con, QUERIES[1])).replace(
        "SORT_DIRECTION_ASC_NULLS_LAST", "SORT_DIRECTION_UNSPECIFIED"
    )
    with pytest.raises(UnsupportedError, match="must be specified"):
        stated_plan(text)
