"""`group_concat` on Spark (#2540): `string_agg`, NULLs skipped and NULL
without values, sorted by `WITHIN GROUP`, and over a window in the frame's
order (spark-string-agg), against DuckDB's, on rows without ties."""

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan

pytestmark = pytest.mark.backend("spark")

T = ibis.table({"k": "int64", "s": "string", "o": "int64"}, name="t")
ROWS = pa.table(
    {
        "k": [1, 1, 1, 1, 2, 3, 3, 4, 4, 5],
        "s": ["b", None, "a", "c", None, "", "", "x", "y", "é"],
        "o": [2, 1, 4, 3, 1, 1, 2, None, 1, 1],
    }
)


@pytest.fixture(scope="module")
def spark():
    from spark_session import session

    return session()


def both(spark, expr) -> tuple[list[tuple], list[tuple]]:
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, expr))

    def rows(engine) -> list[tuple]:
        out = run_plan(con, plan, engine, tie_free=False).to_pylist()
        return sorted((tuple(r.values()) for r in out), key=repr)

    return rows("duckdb"), rows(spark)


def test_ordered_group_concat_is_duckdbs(spark):
    q = T.group_by("k").aggregate(c=T.s.group_concat("|", order_by=T.o))
    duck, got = both(spark, q)
    assert got == duck
    assert (1, "b|c|a") in got and (2, None) in got and (3, "|") in got and (4, "y|x") in got


def test_group_concat_over_a_window_is_duckdbs(spark):
    w = ibis.window(group_by="k", order_by="o", rows=(0, None))
    duck, got = both(spark, T.select("k", "o", c=T.s.group_concat(sep="|").over(w)))
    assert got == duck
    assert (1, 1, "b|c|a") in got and (1, 4, "a") in got and (2, 1, None) in got


def test_unordered_group_concat_of_one_value_per_group(spark):
    q = T.filter(T.o == 1).group_by("k").aggregate(c=T.s.group_concat(", "))
    duck, got = both(spark, q)
    assert got == duck
