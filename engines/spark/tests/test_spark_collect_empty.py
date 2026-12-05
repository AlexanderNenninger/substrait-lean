"""`array_agg` of no values on Spark is the reference's NULL (rulings 316, 330, #2824 S5).

Spark's `collect_list` gives `[]` there (spark-collect-empty). The checker's engine plan
writes a `COUNT` beside it and NULL where that is 0 (`AggShimKind.collect`); every route
to the writer reads that plan (`writer_plan`, #2971), so the writer has no guard of its own."""

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan

pytestmark = pytest.mark.backend("spark")

T = ibis.table({"k": "int64", "x": "int64"}, name="t")
ROWS = pa.table(
    {"k": pa.array([1, 1, 2, 3], pa.int64()), "x": pa.array([None, None, 5, 7], pa.int64())}
)


def _run(query) -> list[dict]:
    con = connect()
    put_table(con, "t", ROWS)
    return run_plan(con, written_plan(plan_json(con, query)), "spark").to_pylist()


def test_a_group_of_nulls_collects_null():
    got = {r["k"]: r["v"] for r in _run(T.group_by("k").aggregate(v=T.x.collect()))}
    assert got == {1: None, 2: [5], 3: [7]}


def test_a_filter_that_keeps_nothing_collects_null():
    (row,) = _run(T.aggregate(v=T.x.collect(where=T.x > 100)))
    assert row["v"] is None
