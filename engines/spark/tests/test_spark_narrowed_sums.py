"""A chain of `INT` sums narrows each step back to 32 bits, and the narrowing
reads its operand four times: in its range test, twice in its error and as
its value. Written as it was read, ten terms of `1 + 1 + …` were 36 MB of
Spark SQL, past the parser's heap (#3298); the operand is now computed once,
below the projection."""

import json

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, put_table, run_plan, written_plan
from sverify.sql import to_sql
from sverify_spark.dialect import SPARK
from sverify_spark.sql import lift_spark

pytestmark = pytest.mark.backend("spark")


def _sum_of_ones(n: int) -> str:
    return "SELECT " + " + ".join(["1"] * n) + " AS s"


def _plan(sql: str, schemas: dict | None = None) -> str:
    return written_plan(json.dumps(lift_spark(sql, schemas or {}).plan))


def test_a_chain_of_sums_grows_linearly():
    sizes = [len(to_sql(json.loads(_plan(_sum_of_ones(n))), SPARK)) for n in range(2, 11)]
    steps = [b - a for a, b in zip(sizes, sizes[1:], strict=False)]
    # Each term adds about the same: on main the tenth term added 27 MB.
    assert max(steps) < 2 * min(steps)
    assert sizes[-1] < 10_000


@pytest.fixture(scope="module")
def spark():
    from spark_session import session

    return session()


def test_the_chain_runs_on_spark(spark):
    con = connect()
    got = run_plan(con, _plan(_sum_of_ones(10)), spark, tie_free=False)
    assert got.to_pylist() == [{"s": 10}]


def test_a_narrowed_sum_still_raises_on_overflow(spark):
    con = connect()
    put_table(con, "t", pa.table({"a": pa.array([2147483647], pa.int32())}))
    plan = _plan("SELECT a + 1 + 1 AS s FROM t", {"t": ibis.schema({"a": "int32"})})
    with pytest.raises(Exception, match="32-bit integer out of range"):
        run_plan(con, plan, spark, tie_free=False)
