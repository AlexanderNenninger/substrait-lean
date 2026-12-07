"""Covariance and correlation on Polars (#2540): Polars's own `pl.cov` and
`pl.corr` (polars-cov, polars-corr-2), clamped and with the reference's NULL
cases, against DuckDB's, equal up to rounding."""

import math

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan

pytestmark = pytest.mark.backend("polars")

T = ibis.table({"k": "string", "x": "float64", "y": "int64"}, name="t")
BIG = 1e12
ROWS = pa.table(
    {
        "k": ["a", "a", "a", "a", "b", "c", "c", "d", "d", "e", "e", "e", "f", "f", "g", "g"],
        "x": [4.0, 7.0, 13.0, 16.0, 1.0, 2.0, 2.0, None, 3.0, BIG + 4, BIG + 7, BIG + 13,
              math.nan, 1.0, math.nan, math.nan],
        "y": [1, 3, None, 10, 5, 1, 2, 4, 4, 8, 14, 26, 1, 2, 3, 4],
    }
)  # fmt: skip


def both(table: pa.Table, expr) -> tuple[list[tuple], list[tuple]]:
    con = connect()
    put_table(con, "t", table)
    plan = written_plan(plan_json(con, expr))

    def rows(engine) -> list[tuple]:
        out = run_plan(con, plan, engine, tie_free=False).to_pylist()
        return sorted((tuple(r.values()) for r in out), key=lambda r: r[0])

    return rows("duckdb"), rows("polars")


def close(a, b) -> bool:
    if a is None or b is None:
        return a is b
    if math.isnan(a) or math.isnan(b):
        return math.isnan(a) and math.isnan(b)
    return math.isclose(a, b, rel_tol=1e-9, abs_tol=1e-9)


def test_covariance_and_correlation_are_duckdbs():
    q = T.group_by("k").aggregate(
        cs=T.x.cov(T.y), cp=T.x.cov(T.y, how="pop"), r=T.x.corr(T.y), rp=T.x.corr(T.y, how="pop")
    )
    duck, got = both(ROWS, q)
    assert [r[0] for r in got] == [r[0] for r in duck]
    for g, d in zip(got, duck, strict=True):
        assert all(close(a, b) for a, b in zip(g[1:], d[1:], strict=True)), (g, d)
    # One pair: NULL sample covariance, 0.0 population; a constant side: NULL correlation.
    by = {r[0]: r for r in got}
    assert by["b"][1] is None and by["b"][2] == 0.0 and by["c"][3] is None


def test_a_filter_and_an_empty_group_give_null():
    q = T.group_by("k").aggregate(c=T.x.cov(T.y, where=T.y > 3), r=T.x.corr(T.y, where=T.y > 3))
    duck, got = both(ROWS, q)
    for g, d in zip(got, duck, strict=True):
        assert all(close(a, b) for a, b in zip(g[1:], d[1:], strict=True)), (g, d)


def test_an_ungrouped_constant_side_is_null_in_every_run():
    """The degenerate `CORR` of one constant side is NaN, 0 or a residue in Polars,
    by threads and morsel size (polars-corr-degenerate-ungrouped): the writer reads
    the flat side from its values, so every run gives the reference's NULL."""
    n = 1000
    rows = pa.table({"x": pa.array([0.1] * n), "y": pa.array(range(n), pa.int64())})
    t = ibis.table({"x": "float64", "y": "int64"}, name="t")
    con = connect()
    put_table(con, "t", rows)
    plan = written_plan(plan_json(con, t.aggregate(r=t.x.corr(t.y))))
    for _ in range(5):
        assert run_plan(con, plan, "polars", tie_free=False).to_pylist() == [{"r": None}]


def test_an_infinite_side_raises():
    rows = pa.table({"k": ["a", "a"], "x": [1.0, math.inf], "y": [1, 2]})
    con = connect()
    put_table(con, "t", rows)
    plan = written_plan(plan_json(con, T.group_by("k").aggregate(c=T.x.cov(T.y))))
    with pytest.raises(Exception, match="of an infinity"):
        run_plan(con, plan, "polars", tie_free=False)
