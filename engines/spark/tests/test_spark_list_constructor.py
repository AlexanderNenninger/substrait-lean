"""A list of computed values on Spark (#2540, ruling 372): the quantile of several
fractions, which the producer writes as `list_prepend(q1, list_prepend(q2, []))`,
against DuckDB's."""

import json
import math

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan
from sverify.errors import UnsupportedError as Unsupported

pytestmark = pytest.mark.backend("spark")

T = ibis.table({"k": "string", "x": "float64", "i": "int64"}, name="t")
ROWS = pa.table(
    {
        "k": ["a", "a", "a", "a", "b", "c", "c", "d", "d"],
        "x": [4.0, 7.0, math.nan, -0.0, 1.0, None, None, math.inf, 2.0],
        "i": [1, 3, None, 10, 5, None, None, 4, 8],
    }
)


@pytest.fixture(scope="module")
def spark():
    from spark_session import session

    return session()


def both(spark, expr) -> tuple[list, list]:
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, expr))

    def rows(engine) -> list:
        out = run_plan(con, plan, engine, tie_free=False).to_pylist()
        return sorted(map(repr, out))

    return rows("duckdb"), rows(spark)


def not_a_constructor(con) -> str:
    """The quantile plan with its list's tail a one-element list literal, not `[]`: a
    `list_prepend` onto a list that is not a constructor's (ruling 372, L2)."""
    plan = json.loads(written_plan(plan_json(con, T.aggregate(q=T.i.quantile([0.5, 0.9])))))

    def walk(j):
        if isinstance(j, dict):
            if "emptyList" in j.get("literal", {}):
                j["literal"] = {"list": {"values": [{"fp64": 0.5}]}}
            for v in j.values():
                walk(v)
        elif isinstance(j, list):
            for v in j:
                walk(v)

    walk(plan)
    return json.dumps(plan)


@pytest.mark.parametrize("col", ["x", "i"])
def test_the_quantiles_of_several_fractions_are_duckdbs(spark, col):
    """A group with no value (`c`) is NULL, not a list of NULLs."""
    duck, got = both(spark, T.group_by("k").aggregate(q=T[col].quantile([0.25, 0.75])))
    assert got == duck


def test_ungrouped_and_with_an_empty_input(spark):
    duck, got = both(spark, T.aggregate(q=T.i.quantile([0.5, 0.1, 0.9])))
    assert got == duck
    duck, got = both(spark, T.filter(T.i > 100).aggregate(q=T.i.quantile([0.5, 0.9])))
    assert got == duck


def test_a_list_prepend_onto_anything_but_a_constructor_stays_refused(spark):
    """Only `list_prepend(a, list_prepend(b, … []))` is the constructor: a NULL list's
    prepend is not pinned by the fact, so the writer refuses any other tail."""
    con = connect()
    put_table(con, "t", ROWS)
    with pytest.raises(Unsupported, match="list_prepend"):
        run_plan(con, not_a_constructor(con), spark, tie_free=False)
