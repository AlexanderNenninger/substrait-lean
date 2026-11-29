"""Casts and time arithmetic on Polars (#2540): TRY_CAST, a date's midnight,
a timestamp plus a count of microseconds, intervals divided, and a time of
day plus an interval or truncated, against DuckDB on their edge values."""

import datetime as dt
import math

import ibis
import pyarrow as pa
import pytest

from sverify.engine import connect, plan_json, put_table, run_plan, written_plan

T = ibis.table({"x": "float64", "n": "int64", "ts": "timestamp"}, name="t")
ROWS = pa.table(
    {
        "x": [1.9, -1.9, math.nan, math.inf, -math.inf, 9.3e18, -9.3e18, None],
        "n": [127, -128, 128, -129, 300, 0, -5, None],
        "ts": pa.array(
            [
                dt.datetime(2024, 1, 1, 23, 30),
                dt.datetime(2024, 1, 1, 0, 0),
                dt.datetime(2024, 1, 1, 12, 59, 59, 999999),
                dt.datetime(1, 1, 1),
                dt.datetime(9999, 12, 31, 23, 59, 59, 999999),
                dt.datetime(2000, 2, 29, 0, 0, 0, 1),
                dt.datetime(1969, 12, 31, 23, 59, 59),
                None,
            ],
            pa.timestamp("us"),
        ),
    }
)

#: Away from the calendar's ends, where both engines raise (D32).
INSIDE = T.filter(T.ts.year().between(2, 9998))


def both(expr) -> tuple[list[dict], list[dict]]:
    con = connect()
    put_table(con, "t", ROWS)
    plan = written_plan(plan_json(con, expr))
    return run_plan(con, plan, "duckdb").to_pylist(), run_plan(con, plan, "polars").to_pylist()


@pytest.mark.parametrize(
    "build",
    [
        lambda: T.select(i=T.x.try_cast("int64"), b=T.n.try_cast("int8")),
        lambda: T.select(d=T.ts.date().cast("timestamp")),
        lambda: INSIDE.select(
            s=INSIDE.ts + INSIDE.n.as_interval("m"), d=INSIDE.ts - INSIDE.n.as_interval("s")
        ),
        lambda: INSIDE.select(h=INSIDE.ts.delta(INSIDE.ts - ibis.interval(days=1), unit="hour")),
        lambda: T.select(
            a=T.ts.time() + ibis.interval(hours=1), b=T.ts.time() - ibis.interval(minutes=45)
        ),
        lambda: T.select(
            h=T.ts.time().truncate("h"), m=T.ts.time().truncate("m"), s=T.ts.time().truncate("s")
        ),
    ],
    ids=["try_cast", "date midnight", "timestamp + count", "delta", "time ± interval", "trunc"],
)
def test_polars_is_duckdbs(build):
    duck, polars = both(build())
    assert polars == duck


def test_try_cast_is_null_where_cast_fails():
    _, polars = both(T.select(i=T.x.try_cast("int64"), b=T.n.try_cast("int8")))
    assert [r["i"] for r in polars] == [1, -1, None, None, None, None, None, None]
    assert [r["b"] for r in polars] == [127, -128, None, None, None, 0, -5, None]


def test_a_time_wraps_past_midnight():
    _, polars = both(T.select(a=T.ts.time() + ibis.interval(hours=1)))
    assert polars[0]["a"] == dt.time(0, 30)
