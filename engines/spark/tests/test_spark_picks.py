"""First, last and ordered lists on Spark (#2540): the group's non-NULL values
sorted by the measure's keys, each with its own direction and place for NULLs
(`array_sort` with a comparator, spark-first-last), against DuckDB's."""

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan

pytestmark = pytest.mark.backend("spark")

T = ibis.table({"k": "int64", "x": "string", "o": "int64", "p": "float64"}, name="t")
ROWS = pa.table(
    {
        "k": [1, 1, 1, 1, 2, 2, 3, 4, 4, 4],
        "x": ["a", "b", None, "c", None, None, "z", "p", "q", "r"],
        "o": [3, None, 1, 2, 1, 2, 7, 1, 1, 2],
        "p": [0.5, float("nan"), 1.0, -0.0, 1.0, 2.0, None, 2.0, 1.0, float("nan")],
    }
)  # fmt: skip


@pytest.fixture(scope="module")
def spark():
    from spark_session import session

    return session()


def both(spark, expr) -> tuple[list[dict], list[dict]]:
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, expr))
    return run_plan(con, plan, "duckdb").to_pylist(), run_plan(con, plan, spark).to_pylist()


@pytest.mark.parametrize(
    "build",
    [
        lambda: T.group_by("k").aggregate(f=T.x.first(order_by=T.o), l=T.x.last(order_by=T.o)),
        lambda: T.group_by("k").aggregate(
            f=T.x.first(order_by=T.o.desc()), l=T.x.last(order_by=[T.o.desc(), T.p])
        ),
        lambda: T.group_by("k").aggregate(a=T.x.argmin(T.p), b=T.x.argmax(T.p)),
        lambda: T.group_by("k").aggregate(c=T.x.collect(order_by=[T.o.desc(), T.p.desc()])),
    ],
    ids=["first, last", "descending", "argmin, argmax", "collect ordered"],
)
def test_spark_is_duckdbs(spark, build):
    duck, got = both(spark, build().order_by("k"))
    assert got == duck


def test_null_keys_sort_last_and_null_values_are_skipped(spark):
    _, got = both(spark, T.group_by("k").aggregate(f=T.x.first(order_by=T.o)).order_by("k"))
    # Group 1: "c" (o = 2) after the NULL value at o = 1; group 2 has no values.
    assert [r["f"] for r in got] == ["c", None, "z", "p"]
