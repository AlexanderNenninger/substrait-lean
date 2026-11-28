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
from decimal import Decimal

import ibis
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
    # Stated as the reference reads it: the plan the front end wrote.
    assert json.loads(stated_plan(json.dumps(open_))) == stated
    # As the checker's `--write` states it (`Rel.writeSorts`).
    assert _directions(json.loads(written_plan(json.dumps(open_)))) == _directions(stated)
    # `writeSorts` is idempotent (`Rel.writeSorts_writeSorts`): a written plan stays.
    assert stated_plan(json.dumps(stated)) == json.dumps(stated)


def _directions(plan: dict) -> list:
    return [k.get("direction") for k in _keys(plan)]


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


@pytest.mark.parametrize("direction", [*DIRECTIONS, "SORT_DIRECTION_ASC_NULLS_LAST"])
def test_stating_costs_no_checker_call(con, monkeypatch, direction):
    """O2: `stated_plan` and `to_sql` never call the checker: a stated plan
    passes through as it is, an open one is rewritten on the JSON."""
    stated = _stated(con, QUERIES[0])
    plan = _with(stated, direction)

    def refuse(*_a, **_k):
        raise AssertionError("the checker was called")

    monkeypatch.setattr(sv_engine, "run_checker", refuse)
    text = json.dumps(plan)
    if direction == "SORT_DIRECTION_ASC_NULLS_LAST":
        assert stated_plan(text) is text
    assert to_sql(plan, "duckdb") == to_sql(stated, "duckdb")


@pytest.mark.parametrize("direction", DIRECTIONS)
def test_the_sql_writer_asserts_a_stated_key(con, direction):
    """O2: a key that reaches the SQL writer unstated is sverify's bug, an
    internal error that asks for a report."""
    from sverify.sql import to_sql as write

    plan = _with(_stated(con, QUERIES[0]), direction)
    with pytest.raises(AssertionError, match="internal error: the SQL writer"):
        write(plan, "duckdb")


@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_an_unstated_window_key_runs_stated(con, engine):
    """A window's key must state its direction in a plan the checker reads
    (`parseSortKey`); a plan built by hand that leaves one open is stated as
    the `SortRel`'s keys are, and runs, as the SQL writer ran it before."""
    stated = _stated(con, QUERIES[1])
    text = json.dumps(stated).replace("SORT_DIRECTION_ASC_NULLS_LAST", "SORT_DIRECTION_UNSPECIFIED")
    assert json.loads(stated_plan(text)) == stated
    assert (
        run_plan(con, text, engine).to_pylist()
        == run_plan(con, json.dumps(stated), engine).to_pylist()
    )


@pytest.mark.parametrize("engine", ["duckdb", "polars"])
def test_an_open_key_over_decimals_runs(engine):
    """No user-facing call starts refusing (ruling 289 O1): a plan built by hand
    with an open key and decimal arithmetic, which `--write`'s gates may refuse
    (#27), is stated without them, and runs and writes as before."""
    c = connect()
    put_table(
        c,
        "d",
        pa.table(
            {
                "a": pa.array(
                    [Decimal("1.25"), None, Decimal("-3.50"), Decimal("2.00")], pa.decimal128(10, 2)
                )
            }
        ),  # fmt: skip
    )
    sql = "SELECT a * a + a AS p FROM d ORDER BY p"
    stated = json.loads(written_plan(substrait_json(c, sql, "portable")))
    open_ = _with(stated, "SORT_DIRECTION_UNSPECIFIED")
    want = run_plan(c, json.dumps(stated), engine).to_pylist()
    assert run_plan(c, json.dumps(open_), engine).to_pylist() == want
    assert to_sql(open_, "duckdb") == to_sql(stated, "duckdb")


#: O4: the plans `verify` builds under an engine's semantics state every
#: placement, so `stated_plan` never writes the reference's NULLS LAST for them.
IBIS_ORDERS = {
    "order_by": lambda t: t.order_by("a"),
    "order_by desc": lambda t: t.order_by(t.a.desc()),
    "window": lambda t: t.mutate(n=ibis.row_number().over(order_by="a")),
    "ordered collect": lambda t: t.group_by("g").aggregate(c=t.a.collect(order_by="a")),
    "ordered first": lambda t: t.group_by("g").aggregate(f=t.a.first(order_by="a")),
}
SQL_ORDERS = (
    "SELECT g, a FROM r ORDER BY a",
    "SELECT g, a FROM r ORDER BY a DESC",
    "SELECT g, a, row_number() OVER (ORDER BY a) AS n FROM r",
)


def _semantics(name: str) -> str:
    from sverify import profiles

    if profiles.find(name) is None:
        pytest.skip(f"{name} is not installed")
    return name


@pytest.mark.parametrize("semantics", ["polars", "spark"])
@pytest.mark.parametrize("build", list(IBIS_ORDERS))
def test_ibis_plans_state_every_placement_under_engine_semantics(semantics, build):
    import sverify as sv

    t = ibis.table({"g": "int64", "a": "int64"}, name="r")
    report = sv.verify(IBIS_ORDERS[build](t), semantics=_semantics(semantics))
    plan = json.loads(report.internal_plan or "{}")
    assert list(_all_keys(plan)), build
    assert sorts_stated(plan), build


@pytest.mark.parametrize("semantics", ["duckdb", "portable"])
@pytest.mark.parametrize("sql", SQL_ORDERS)
def test_sql_plans_state_every_placement(semantics, sql):
    """The SQL lift's plans, under the semantics it is read under."""
    import sverify as sv

    t = ibis.table({"g": "int64", "a": "int64"}, name="r")
    report = sv.verify(sql, tables={"r": t}, semantics=semantics)
    plan = json.loads(report.internal_plan or "{}")
    assert list(_all_keys(plan)), sql
    assert sorts_stated(plan), sql


@pytest.mark.parametrize("semantics", ["polars", "spark"])
def test_sql_never_reaches_an_engines_semantics(semantics):
    """So the Ibis producer is the one front end whose plans an engine's
    semantics reads."""
    import sverify as sv

    t = ibis.table({"g": "int64", "a": "int64"}, name="r")
    with pytest.raises(ValueError, match="SQL is DuckDB's"):
        sv.verify(SQL_ORDERS[0], tables={"r": t}, semantics=_semantics(semantics))


def _all_keys(node: object):
    """Every sort key: a `SortRel`'s, a window's and a measure's."""
    if isinstance(node, dict):
        if isinstance(sorts := node.get("sorts"), list):
            yield from sorts
        for v in node.values():
            yield from _all_keys(v)
    elif isinstance(node, list):
        for v in node:
            yield from _all_keys(v)
