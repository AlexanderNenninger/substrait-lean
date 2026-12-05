"""Spark's `first` and `last` without NULLs (`AggFn.pick`, the writer's
`pick`): `first(v)` without a sort, and the end of the group's values sorted by
the keys with one, against the reference, which skips NULLs (`Measure.inputs`,
D78). Spark's `first` and `last` keep them (spark-first-last): the checker's
plan filters them out (`AggShimKind.nulls`), and the writer writes that filter
as the aggregate's `FILTER (WHERE …)`, not as a NULL mask (ruling 347)."""

from __future__ import annotations

import json

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan
from sverify.testing import inline_tables, lean_rows

pytestmark = pytest.mark.backend("spark")

T = ibis.table({"k": "int64", "x": "string", "o": "int64"}, name="t")
#: Group 1: NULLs before and after the first value in `o`'s order; 2: only
#: NULLs; 3: one value among NULLs; 4: no NULL.
ROWS = [
    (1, None, 1), (1, "b", 2), (1, None, 3), (1, "c", 4), (1, None, 5),
    (2, None, 1), (2, None, 2),
    (3, None, 1), (3, "z", 2), (3, None, 3),
    (4, "p", 1), (4, "q", 2),
]  # fmt: skip


@pytest.fixture(scope="module")
def spark():
    from spark_session import session

    return session()


def lean_and_spark(spark, expr: ibis.Expr) -> tuple[list, list]:
    con = connect()
    put_table(con, "t", pa.table({c: [r[i] for r in ROWS] for i, c in enumerate("kxo")}))
    plan = written_plan(plan_json(con, expr))
    lean = lean_rows(json.dumps(inline_tables(json.loads(plan), {"t": ROWS})))
    got = [tuple(r.values()) for r in run_plan(con, plan, spark).to_pylist()]
    return sorted(lean, key=repr), sorted(got, key=repr)


@pytest.mark.parametrize(
    "build",
    [
        lambda: T.group_by("k").aggregate(f=T.x.first(order_by=T.o), l=T.x.last(order_by=T.o)),
        lambda: T.group_by("k").aggregate(
            f=T.x.first(order_by=T.o.desc()), l=T.x.last(order_by=T.o.desc())
        ),
    ],
    ids=["ascending", "descending"],
)
def test_first_and_last_skip_nulls(spark, build) -> None:
    lean, got = lean_and_spark(spark, build())
    assert got == lean
    rows = {r[0]: r[1:] for r in got}
    assert rows[2] == (None, None)  # only NULLs: NULL, as for no values


def test_one_value_among_nulls_without_an_order(spark) -> None:
    """`first(v) FILTER (WHERE …)`: the plan's filter skips the NULLs."""
    lean, got = lean_and_spark(
        spark, T.filter(T.k == 3).group_by("k").aggregate(f=T.x.first(), l=T.x.last())
    )
    assert got == lean == [(3, "z", "z")]


def test_no_rows_give_null(spark) -> None:
    lean, got = lean_and_spark(spark, T.filter(T.k < 0).aggregate(f=T.x.first(order_by=T.o)))
    assert got == lean == [(None,)]


@pytest.mark.parametrize(
    "build",
    [
        lambda: T.group_by("k").aggregate(
            f=T.x.first(order_by=T.o, where=T.o > 1), l=T.x.last(order_by=T.o, where=T.o < 5)
        ),
        lambda: T.filter(T.k == 3).group_by("k").aggregate(f=T.x.first(where=T.o >= 2)),
    ],
    ids=["ordered", "unordered"],
)
def test_filtered_first_and_last_skip_nulls(spark, build) -> None:
    """A user's filter beside the NULLs: a NULL among the kept rows is skipped,
    a value among the dropped rows is not read."""
    lean, got = lean_and_spark(spark, build())
    assert got == lean
