"""Spark's named renderings (ruling 314, #2824 S2 and S8): each writer hook that
composes Spark's functions for one model function, run on Spark against the
reference over that function's edge classes. `Lowering.sparkRenderings` names
them and `docs/trusted-base.md` lists them; a failure here is a bug in the
rendering."""

from __future__ import annotations

import datetime as dt
import json
import math
from decimal import Decimal as D
from typing import Any

import ibis
import pyarrow as pa
import pytest

from sverify._lean_eval import LeanRaised, inline_tables, lean_values
from sverify.engine import written_plan
from sverify.ibis_substrait import to_substrait
from sverify.routes import EngineSettingsError
from sverify.sql import Unsupported
from sverify.sql.core import Dec
from sverify.sql.core._base import to_sql
from sverify_spark import engine as spark_engine
from sverify_spark.dialect import SPARK, SPARK_CONF

pytestmark = pytest.mark.backend("spark")

ZONE = "spark.sql.session.timeZone"
EPOCH = dt.datetime(1970, 1, 1)


def _code(v: Any) -> Any:
    """A Spark value as the reference prints it: a timestamp's microseconds
    since 1970, a date's days, a time of day's microseconds since midnight."""
    if isinstance(v, dt.datetime):
        return (v - EPOCH) // dt.timedelta(microseconds=1)
    if isinstance(v, dt.date):
        return (v - EPOCH.date()).days
    if isinstance(v, dt.time):
        return ((v.hour * 60 + v.minute) * 60 + v.second) * 1_000_000 + v.microsecond
    return v


def _agree(expr: ibis.Table, name: str, table: pa.Table) -> None:
    """Spark's rows of `expr` over `table` are the reference's (`Rel.eval`)."""
    spark = spark_engine.session()
    spark_engine.put_tables({name: table}, spark)
    plan = written_plan(json.dumps(to_substrait(expr)))
    got = sorted(tuple(map(_code, r)) for r in spark.sql(to_sql(plan, SPARK)).collect())
    rows = [tuple(r.values()) for r in table.to_pylist()]
    want = sorted(lean_values(json.dumps(inline_tables(json.loads(plan), {name: rows}))))
    assert got == want


def _raise(expr: ibis.Table, name: str, table: pa.Table) -> None:
    """Spark raises on `expr` over `table`, and so does the reference."""
    spark = spark_engine.session()
    spark_engine.put_tables({name: table}, spark)
    plan = written_plan(json.dumps(to_substrait(expr)))
    with pytest.raises(Exception, match="outside the reference"):
        spark.sql(to_sql(plan, SPARK)).collect()
    rows = [tuple(r.values()) for r in table.to_pylist()]
    with pytest.raises(LeanRaised):
        lean_values(json.dumps(inline_tables(json.loads(plan), {name: rows})))


def _instants(values: list[dt.datetime]) -> pa.Table:
    return pa.table({"i": range(len(values)), "ts": pa.array(values, pa.timestamp("us"))})


T = ibis.table({"i": "int64", "ts": "timestamp"}, name="t")

# -- date_part ----------------------------------------------------------------

#: All seven days in the first and the last week of the reference's years, and
#: a second's fraction at its ends, before and after 1970.
PARTS = [
    *(dt.datetime(1, 1, d, 1, 2, 3, 400_000) for d in range(1, 8)),
    *(dt.datetime(9999, 12, d, 23, 59, 59, 999_999) for d in range(25, 32)),
    dt.datetime(2023, 12, 31, 12, 34, 56, 500_000),
    dt.datetime(1970, 1, 1, 0, 0, 0, 1),
    dt.datetime(1969, 12, 31, 23, 59, 59, 999_999),
    dt.datetime(2024, 2, 29, 0, 0, 59, 999_000),
]


def test_date_part_is_the_references() -> None:
    """`date_part`'s hooks: `dow` from `dayofweek`, the week and day of the
    year, and the second, millisecond and microsecond from `extract(SECOND)`."""
    ts = T.ts
    _agree(
        T.select(
            "i",
            dow=ts.day_of_week.index(),
            doy=ts.day_of_year(),
            w=ts.week_of_year(),
            s=ts.second(),
            ms=ts.millisecond(),
            us=ts.microsecond(),
        ),
        "t",
        _instants(PARTS),
    )


# -- date_trunc ---------------------------------------------------------------

#: The first and the last instant of a day and of a month, a leap day among
#: them, and the ends of the reference's timestamps.
EDGES = [
    dt.datetime(2024, 2, 29),
    dt.datetime(2024, 2, 29, 23, 59, 59, 999_999),
    dt.datetime(2024, 3, 1),
    dt.datetime(2024, 1, 31, 23, 59, 59, 999_999),
    dt.datetime(2023, 12, 31, 23, 59, 59, 999_999),
    dt.datetime(1969, 12, 31, 23, 59, 59, 999_999),
    dt.datetime(2021, 1, 3, 5, 6, 7, 123_456),
    dt.datetime(1, 1, 1),
    dt.datetime(9999, 12, 31, 23, 59, 59, 999_999),
]
UNITS = ["Y", "Q", "M", "W", "D", "h", "m", "s", "ms"]


def _truncations() -> ibis.Table:
    return T.select("i", **{f"u{n}": T.ts.truncate(u) for n, u in enumerate(UNITS)})


def test_date_trunc_is_the_references() -> None:
    _agree(_truncations(), "t", _instants(EDGES))


def test_date_trunc_reads_no_session_time_zone() -> None:
    """Under another session time zone the renderings give the same values
    on timestamps away from the ends of the range, whose guard reads the
    instant through `TIMESTAMP_LTZ`, and so the zone. sverify refuses such a
    session (`check_pinned`, spark-time-zones)."""
    spark = spark_engine.session()
    middle = _instants(EDGES[:-2])
    for zone in ("America/Los_Angeles", "Asia/Kolkata"):
        spark.conf.set(ZONE, zone)
        try:
            _agree(_truncations(), "t", middle)
            with pytest.raises(EngineSettingsError, match="timeZone"):
                spark_engine.check_pinned(spark)
        finally:
            spark.conf.set(ZONE, SPARK_CONF[ZONE])


# -- add_months ---------------------------------------------------------------

#: Month ends, a leap day and the time of day, each way.
MONTH_ENDS = [
    dt.datetime(2024, 1, 31, 12, 34, 56, 789_000),
    dt.datetime(2023, 1, 31, 23, 59, 59, 999_999),
    dt.datetime(2024, 2, 29, 0, 0, 0, 1),
    dt.datetime(2024, 3, 31, 6, 0),
    dt.datetime(2024, 12, 31, 18, 30),
    dt.datetime(1, 1, 31),
    dt.datetime(9999, 11, 30, 23, 59, 59, 999_999),
]


def test_add_months_to_a_timestamp_is_the_references() -> None:
    """`ts + INTERVAL m MONTH` clamps to the month's end and keeps the time of
    day; the DATE of the result agrees too."""
    m = ibis.interval(months=1)
    y = ibis.interval(months=12)
    _agree(
        T.select("i", a=T.ts + m, b=T.ts - m, c=T.ts + y, d=(T.ts + m).date()),
        "t",
        _instants(MONTH_ENDS[:-2]),
    )
    _agree(T.select("i", a=T.ts + m), "t", _instants(MONTH_ENDS[-2:]))
    _agree(T.select("i", b=T.ts - m), "t", _instants(MONTH_ENDS[-1:]))
    # Past the reference's first and last month, both raise.
    _raise(T.select("i", b=T.ts - m), "t", _instants(MONTH_ENDS[-2:-1]))
    _raise(T.select("i", a=T.ts + y), "t", _instants(MONTH_ENDS[-1:]))


def test_add_months_to_a_date_is_the_references() -> None:
    days = [d.date() for d in MONTH_ENDS[:-2]]
    u = ibis.table({"i": "int64", "d": "date"}, name="u")
    m = ibis.interval(months=1)
    table = pa.table({"i": range(len(days)), "d": pa.array(days, pa.date32())})
    _agree(u.select("i", a=u.d + m, b=u.d - m), "u", table)


# -- time_add -----------------------------------------------------------------


def test_a_time_of_day_wraps_past_midnight_both_ways() -> None:
    """`TIME ± INTERVAL` is `timeOfDay (t + c)`: past midnight it wraps, where
    Spark's own raises (spark-time-type)."""
    times = [dt.time(0), dt.time(0, 0, 0, 1), dt.time(0, 30), dt.time(23, 30)]
    times += [dt.time(23, 59, 59, 999_999), dt.time(12)]
    table = pa.table({"i": range(len(times)), "t": pa.array(times, pa.time64("us"))})
    u = ibis.table({"i": "int64", "t": "time"}, name="u")
    hour, us = ibis.interval(hours=1), ibis.interval(microseconds=1)
    day = ibis.interval(hours=23, minutes=59, seconds=59, microseconds=999_999)
    _agree(
        u.select("i", a=u.t + hour, b=u.t - hour, c=u.t + us, d=u.t - us, e=u.t + day),
        "u",
        table,
    )


# -- decimal_div --------------------------------------------------------------


def _round_div(u: int, n: int) -> int | None:
    """`roundDivInt?` (`core/Sverify/Core/Expr.lean`): `u / n` rounded half
    away from zero, None for `n = 0`."""
    if n == 0:
        return None
    q = (2 * abs(u) + abs(n)) // (2 * abs(n))
    return q if (u < 0) == (n < 0) else -q


#: Unscaled dividends: zero, both signs, the halves of the divisors below, the
#: bounds of 64 bits, and a remainder just below and above a half.
UNITS_ = [0, 1, -1, 5, -5, 25, 15, -15, 7, -21, 999_999, 10**17 - 1, -(10**17) + 3, 2**62 + 1]
#: Divisors: ±1, ±2 (exact halves), the bounds of 64 bits, zero.
DIVISORS = [1, -1, 2, -2, 3, 7, -8, 14, 0, 2**63 - 1, -(2**63), 10**18 + 1]


def _quotients(p: int, s: int, k: Dec) -> list[tuple[int, int, int | None]]:
    """Dividends of `p` digits at scale `s` by each divisor, with the largest
    remainder each divisor leaves (`|n| - 1`, the rendering's largest
    intermediate), and the reference's quotient at scale `k.s`."""
    us = [u for u in UNITS_ if abs(u) < 10**p] + [10**p - 1, -(10**p) + 1]
    us += [abs(n) - 1 for n in DIVISORS if 0 < abs(n) - 1 < 10**p]
    fits = [(u, n, _round_div(u * 10 ** (k.s - s), n)) for u in us for n in DIVISORS]
    # A quotient past `k` raises on Spark and in the reference, and would fail
    # the whole query here.
    return [(u, n, w) for u, n, w in fits if w is None or abs(w) < 10**k.p]


@pytest.mark.parametrize(
    ("p", "s", "k"),
    [
        (10, 2, Dec(14, 6)),
        (20, 0, Dec(24, 4)),
        (30, 8, Dec(34, 12)),
        (18, 3, Dec(38, 6)),
        (21, 5, Dec(37, 12)),
        (6, 0, Dec(6, 0)),
        # The widest the rendering takes: 38 digits at 6 places, 37 at 12.
        (38, 6, Dec(38, 6)),
        (37, 12, Dec(37, 12)),
        (32, 0, Dec(36, 4)),
    ],
)
def test_decimal_division_is_the_exact_quotient_rounded_half_away(p: int, s: int, k: Dec) -> None:
    """`decimal_div` on Spark is `roundDivInt?` of the unscaled values at
    every divisor, where Spark's own `/` rounds at a scale of its own first
    (spark-decimal-arith)."""
    pairs = _quotients(p, s, k)
    data = pa.table(
        {
            "a": pa.array([D(f"{u}E-{s}") for u, _, _ in pairs], pa.decimal128(p, s)),
            "n": pa.array([n for _, n, _ in pairs], pa.int64()),
        }
    )
    spark = spark_engine.session()
    spark_engine.put_tables({"dd": data}, spark)
    sql = f"SELECT {SPARK.decimal_div(f'CAST(a AS DECIMAL({p}, {s}))', 'n', s, k)} AS q FROM dd"
    got = [r.q for r in spark.sql(sql).collect()]
    for (u, n, want), g in zip(pairs, got, strict=True):
        assert g == (None if want is None else D(f"{want}E-{k.s}")), (u, n, g, want)


@pytest.mark.parametrize("k", [Dec(38, 13), Dec(38, 4), Dec(38, 7)])
def test_a_quotient_past_the_renderings_bounds_is_refused(k: Dec) -> None:
    """Past 12 places, 32 integer digits, or 37 digits at more than 6 places."""
    with pytest.raises(Unsupported, match="spark-decimal-arith"):
        SPARK.decimal_div("a", "n", 0, k)


# -- `BinFn.pair` (#2824 S10): `CASE … IS NULL … THEN NULL ELSE array(a, b) END` ----------

PAIR = ibis.table({"g": "int64", "x": "float64", "y": "float64"}, name="pt")
#: One group per edge class: complete pairs only; a NULL in `x`, in `y` and in both beside
#: complete pairs; one complete pair; no complete pair. Small integers keep every
#: covariance exact.
PAIR_ROWS = [
    (0, 1.0, 2.0), (0, 2.0, 4.0), (0, 3.0, 7.0),
    (1, 1.0, 2.0), (1, None, 5.0), (1, 2.0, 4.0), (1, 3.0, 7.0),
    (2, 1.0, 2.0), (2, 4.0, None), (2, 2.0, 4.0), (2, 3.0, 7.0),
    (3, None, None), (3, 1.0, 2.0), (3, 2.0, 4.0), (3, 3.0, 7.0),
    (4, 5.0, 1.0), (4, None, 3.0),
    (5, None, 1.0), (5, 2.0, None), (5, None, None),
]  # fmt: skip


def _close(a: Any, b: Any) -> bool:
    if isinstance(a, float) and isinstance(b, float):
        return a == b or (a != a and b != b) or abs(a - b) <= 5e-7
    return a == b


@pytest.mark.parametrize(
    "agg",
    [lambda t: t.x.cov(t.y, how="sample"), lambda t: t.x.cov(t.y, how="pop"),
     lambda t: t.x.corr(t.y)],
    ids=["covar_samp", "covar_pop", "corr"],
)  # fmt: skip
def test_pair_skips_a_row_with_a_null_on_either_side(agg) -> None:
    """The covariance and the correlation read the complete pairs only."""
    spark = spark_engine.session()
    table = pa.table(
        dict(zip("gxy", zip(*PAIR_ROWS, strict=True), strict=True)),
        schema=pa.schema([("g", pa.int64()), ("x", pa.float64()), ("y", pa.float64())]),
    )
    spark_engine.put_tables({"pt": table}, spark)
    plan = written_plan(json.dumps(to_substrait(PAIR.group_by("g").aggregate(v=agg(PAIR)))))
    got = sorted(tuple(r) for r in spark.sql(to_sql(plan, SPARK)).collect())
    want = sorted(lean_values(json.dumps(inline_tables(json.loads(plan), {"pt": PAIR_ROWS}))))
    assert len(got) == len(want)
    for r, w in zip(got, want, strict=True):
        assert all(_close(a, b) for a, b in zip(r, w, strict=True)), (r, w)


@pytest.mark.parametrize("a", [None, 1.5, -0.0, float("inf"), float("nan")])
@pytest.mark.parametrize("b", [None, 2.0, 0.0, float("-inf")])
def test_pair_is_the_models_pair(a, b) -> None:
    """`pair` alone is `BinFn.pair`: NULL when either double is, else the two. Spark's
    covariances skip such a row themselves, so the test above holds without the guard;
    this one does not."""
    lit = lambda v: "CAST(NULL AS DOUBLE)" if v is None else SPARK.float_lit(v)  # noqa: E731
    sql = f"SELECT {SPARK.pair('a', 'b')} AS p FROM (SELECT {lit(a)} AS a, {lit(b)} AS b)"
    got = spark_engine.session().sql(sql).collect()[0].p
    if a is None or b is None:
        assert got is None
    else:
        assert got is not None and all(_close(x, y) for x, y in zip(got, [a, b], strict=True))


# -- One function each: integer power, round to digits, case mapping, decimal to double, --
# -- list element (#2824 S1, S3, S7, S9, S10) ---------------------------------------------


def _strip_power_cast(plan: dict) -> dict:
    """The integer `power` without Ibis's cast of its result to a double."""

    def walk(node: Any) -> None:
        if isinstance(node, dict):
            c = node.get("cast")
            if c and "scalarFunction" in c.get("input", {}):
                f = c["input"]["scalarFunction"]
                f["outputType"] = {"i64": {"nullability": "NULLABILITY_NULLABLE"}}
                node.clear()
                node["scalarFunction"] = f
            for v in list(node.values()):
                walk(v)
        elif isinstance(node, list):
            for v in node:
                walk(v)

    walk(plan["relations"])
    return plan


def _agree_within(expr: ibis.Table, name: str, table: pa.Table, fix=None) -> None:
    """Spark's rows are the reference's: doubles within Lean's printed six decimals, and
    a raise on both sides where the reference raises."""
    spark = spark_engine.session()
    spark_engine.put_tables({name: table}, spark)
    p = to_substrait(expr)
    plan = written_plan(json.dumps(fix(p) if fix else p))
    rows = [tuple(r.values()) for r in table.to_pylist()]
    try:
        want = lean_values(json.dumps(inline_tables(json.loads(plan), {name: rows})))
    except LeanRaised:
        with pytest.raises(Exception):  # noqa: B017, PT011
            spark.sql(to_sql(plan, SPARK)).collect()
        return
    got = [tuple(map(_code, r)) for r in spark.sql(to_sql(plan, SPARK)).collect()]

    def key(r: tuple) -> str:
        return repr(tuple(round(v, 4) if isinstance(v, float) else v for v in r))

    got, want = sorted(got, key=key), sorted(want, key=key)
    assert len(got) == len(want), (got, want)
    for r, w in zip(got, want, strict=True):
        assert all(_close(float(a) if isinstance(a, D) else a, float(b) if isinstance(b, D) else b)
                   for a, b in zip(r, w, strict=True)), (r, w)  # fmt: skip


POW = ibis.table({"i": "int64", "a": "int64", "n": "int64"}, name="pw")


@pytest.mark.parametrize(
    ("a", "n"),
    [(a, n) for a in (0, 1, -1, 2, -2, 3, -3, 10, 2**31, -(2**31))
     for n in (0, 1, 2, 3, 39, 62, 63, 64, -1)]
    + [(2**62, 1), (-(2**63), 1), (2**63 - 1, 1), (None, 2), (2, None)],
)  # fmt: skip
def test_an_integer_power_is_the_models(a, n) -> None:
    """`power` of integers (S1): a chain of checked products, exact in 64 bits, raising
    where the reference raises (past 64 bits, a negative exponent)."""
    table = pa.table({"i": [0], "a": pa.array([a], pa.int64()), "n": pa.array([n], pa.int64())})
    _agree_within(POW.select("i", p=POW.a**POW.n), "pw", table, _strip_power_cast)


FT = ibis.table({"i": "int64", "x": "float64"}, name="ft")
_HALVES = [0.5, 1.5, 2.5, -0.5, -2.5, 0.125, 0.375, 1.005, 2.675, -2.675, 123456789.125, 0.0,
           -0.0, 1e300, float("inf"), float("-inf"), float("nan"), None]  # fmt: skip


@pytest.mark.parametrize("d", [1, 2, 3, -1, -2, 15, 17, 308, -308, -309])
def test_round_to_digits_is_the_models(d) -> None:
    """`ROUND(x, d)` (S3): `ROUND(x · 10ᵈ) / 10ᵈ`, `x` where that is not finite, as
    `FloatCode.roundTo`, at halves, at the digits' limits and at non-finite values;
    small values scaled by 2⁴⁰, exactly, so a wrong last digit shows."""
    table = pa.table({"i": range(len(_HALVES)), "x": pa.array(_HALVES, pa.float64())})
    _agree_within(FT.select("i", r=FT.x.round(d)), "ft", table)
    small = [v for v in _HALVES if v is None or (math.isfinite(v) and abs(v) < 1e10)]
    table = pa.table({"i": range(len(small)), "x": pa.array(small, pa.float64())})
    _agree_within(FT.select("i", r=FT.x.round(d) * 2.0**40), "ft", table)


ST = ibis.table({"i": "int64", "s": "string"}, name="st")


@pytest.mark.parametrize("fn", ["upper", "lower"])
def test_case_mapping_is_the_models(fn) -> None:
    """`upper` and `lower` (S7) through the `UNICODE` collation, so no executor's locale
    reads them (spark-case-collated)."""
    texts = ["", "abc", "ABC", "aBc1", "éÉàÀüÜ", "ñÑçÇ", "ÿ", "a b\tc", None]
    table = pa.table({"i": range(len(texts)), "s": pa.array(texts, pa.string())})
    _agree_within(ST.select("i", r=getattr(ST.s, fn)()), "st", table)


DT = ibis.table({"i": "int64", "a": "decimal(10, 2)"}, name="dt")


def test_a_decimal_to_double_is_the_nearest_double() -> None:
    """A decimal to DOUBLE (S9) through its text (spark-decimal-to-double)."""
    vals = [None, "0", "-0.01", "0.01", "0.1", "0.3", "1.5", "-1.5", "2.25", "-0.07",
            "12345678.91", "99999999.99", "-99999999.99"]  # fmt: skip
    table = pa.table({"i": range(len(vals)),
                      "a": pa.array([None if v is None else D(v) for v in vals],
                                    pa.decimal128(10, 2))})  # fmt: skip
    _agree_within(DT.select("i", r=DT.a.cast("float64")), "dt", table)


LT = ibis.table({"i": "int64", "l": "array<int64>"}, name="lt")


@pytest.mark.parametrize("k", [0, 1, 2, 5, -1, -3, -5])
def test_a_list_element_is_the_models(k) -> None:
    """A list's element (S10) by `try_element_at`: NULL past either end, where Spark's
    own `element_at` raises under ANSI (spark-list-index)."""
    lists = [[1, 2, 3], [7], [], [None, 4], None]
    table = pa.table({"i": range(len(lists)), "l": pa.array(lists, pa.list_(pa.int64()))})
    _agree_within(LT.select("i", r=LT.l[k]), "lt", table)


# -- Renderings shared with DuckDB's writer: LIKE, strftime, bucket -----------------------

_LIKE_TEXTS = ["a", "a\\", "a\\\\", "ab", "%", "_", "\\", "\\\\", "a%", "a_b", "", None]


@pytest.mark.parametrize(
    "pattern",
    ["a\\", "a\\\\", "a\\\\\\", "%\\", "\\%", "a_\\", "\\", "\\\\", "a%", "\\_", "%", "a\\_b"],
)
def test_like_with_a_trailing_backslash(pattern) -> None:
    """`LIKE … ESCAPE '\\'` (`like_pattern`): a trailing backslash stands for itself, so the
    writer escapes it."""
    table = pa.table({"i": range(len(_LIKE_TEXTS)), "s": pa.array(_LIKE_TEXTS, pa.string())})
    _agree_within(ST.select("i", r=ST.s.like(pattern)), "st", table)


TT = ibis.table({"i": "int64", "ts": "timestamp"}, name="tt")
_STAMPS = [
    dt.datetime(2024, 1, 1),
    dt.datetime(2024, 12, 31, 23, 59, 59, 999999),
    dt.datetime(1, 1, 1),
    dt.datetime(9999, 12, 31, 23, 59, 59),
    dt.datetime(2024, 2, 29, 12, 5, 7),
    dt.datetime(1969, 12, 31, 23, 59, 59, 500000),
    None,
]


@pytest.mark.parametrize(
    "fmt", ["%Y-%m-%d %H:%M:%S", "%Y%m%d", "%j", "%H:%M", "%F %T %j %%", "%%", "x", ""]
)
def test_strftime_from_date_parts(fmt) -> None:
    """`strftime` (`_Writer.strftime`): fields from `date_part`, padded; NULL for a NULL
    timestamp whatever the format (#2837)."""
    table = pa.table({"i": range(len(_STAMPS)), "ts": pa.array(_STAMPS, pa.timestamp("us"))})
    _agree_within(TT.select("i", r=TT.ts.strftime(fmt)), "tt", table)


_IN_RANGE = [
    dt.datetime(2024, 1, 1),
    dt.datetime(2024, 12, 31, 23, 59, 59, 999999),
    dt.datetime(2024, 2, 29, 12, 5, 7, 123456),
    dt.datetime(1969, 12, 31, 23, 59, 59, 500000),
    dt.datetime(1970, 1, 1, 0, 0, 6, 999999),
    dt.datetime(1960, 3, 1, 0, 7),
    None,
]


@pytest.mark.parametrize(
    "kw",
    [
        dict(seconds=7),
        dict(minutes=15),
        dict(hours=1),
        dict(hours=5),
        dict(days=1),
        dict(days=3),
        dict(minutes=15, offset=ibis.interval(minutes=5)),
        dict(minutes=15, offset=ibis.interval(minutes=-5)),
    ],
    ids=lambda kw: ",".join(f"{k}={v}" for k, v in kw.items()),
)
def test_bucket_from_integer_microseconds(kw) -> None:
    """`bucket` (`Time.bucket`): the floor of the microseconds since the origin to the
    width, by integer `%`, before and after 1970."""
    table = pa.table({"i": range(len(_IN_RANGE)), "ts": pa.array(_IN_RANGE, pa.timestamp("us"))})
    _agree_within(TT.select("i", r=TT.ts.bucket(**kw)), "tt", table)
