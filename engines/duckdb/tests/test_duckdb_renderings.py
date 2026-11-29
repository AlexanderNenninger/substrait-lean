"""DuckDB's named renderings (ruling 314, #2824): each writer hook that composes
DuckDB's functions for one model function, run on DuckDB against the reference
over that function's edge classes. `Lowering.duckdbRenderings` names them and
`docs/trusted-base.md` lists them; a failure here is a bug in the rendering."""

from __future__ import annotations

import json
import math

import duckdb
import ibis
import pyarrow as pa
import pytest

from sverify._lean_eval import LeanRaised, inline_tables, lean_values
from sverify.engine import connect, put_table, run_plan, written_plan
from sverify.ibis_substrait import to_substrait

T = ibis.table({"g": "int64", "x": "float64", "y": "float64"}, name="t")

#: `BinFn.pair`'s edge classes, one group each: complete pairs only; a NULL in `x`, in
#: `y` and in both beside complete pairs; one complete pair; no complete pair. The values
#: are small integers, so every covariance and correlation is exact.
PAIR_ROWS = [
    (0, 1.0, 2.0), (0, 2.0, 4.0), (0, 3.0, 7.0),
    (1, 1.0, 2.0), (1, None, 5.0), (1, 2.0, 4.0), (1, 3.0, 7.0),
    (2, 1.0, 2.0), (2, 4.0, None), (2, 2.0, 4.0), (2, 3.0, 7.0),
    (3, None, None), (3, 1.0, 2.0), (3, 2.0, 4.0), (3, 3.0, 7.0),
    (4, 5.0, 1.0), (4, None, 3.0),
    (5, None, 1.0), (5, 2.0, None), (5, None, None),
]  # fmt: skip


def _same(a: object, b: object) -> bool:
    if isinstance(a, float) and isinstance(b, float):
        return a == b or (math.isnan(a) and math.isnan(b)) or abs(a - b) <= 5e-7
    return a == b


def _agree(expr: ibis.Table) -> None:
    """DuckDB's rows of `expr` over `PAIR_ROWS` are the reference's (`Rel.eval`)."""
    con = connect()
    put_table(con, "t", pa.table(dict(zip("gxy", zip(*PAIR_ROWS, strict=True), strict=True)),
                                 schema=pa.schema([("g", pa.int64()), ("x", pa.float64()),
                                                   ("y", pa.float64())])))  # fmt: skip
    plan = written_plan(json.dumps(to_substrait(expr)))
    got = sorted(tuple(r.values()) for r in run_plan(con, plan, "duckdb").to_pylist())
    want = sorted(lean_values(json.dumps(inline_tables(json.loads(plan), {"t": PAIR_ROWS}))))
    assert len(got) == len(want)
    for r, w in zip(got, want, strict=True):
        assert all(_same(a, b) for a, b in zip(r, w, strict=True)), (r, w)


@pytest.mark.parametrize(
    "agg",
    [lambda t: t.x.cov(t.y, how="sample"), lambda t: t.x.cov(t.y, how="pop"),
     lambda t: t.x.corr(t.y)],
    ids=["covar_samp", "covar_pop", "corr"],
)  # fmt: skip
def test_pair_skips_a_row_with_a_null_on_either_side(agg):
    """`pair` (`Dialect.pair`) is NULL where either double is, so the covariance and the
    correlation read the complete pairs only: a group of one complete pair has no sample
    covariance, a group of none no value at all."""
    _agree(T.group_by("g").aggregate(v=agg(T)))


def _pair(a: float | None, b: float | None) -> list[float] | None:
    """`BinFn.pair`, as `core/Sverify/Core/Expr.lean` states it: NULL if either is."""
    return None if a is None or b is None else [a, b]


@pytest.mark.parametrize("a", [None, 1.5, -0.0, math.inf, math.nan])
@pytest.mark.parametrize("b", [None, 2.0, 0.0, -math.inf])
def test_pair_is_the_models_pair(a, b):
    """The rendering of `pair` alone is the model's: NULL when either double is, else
    the two. DuckDB's own covariances skip a row with a NULL on either side too, so
    the aggregate test above holds without the guard; this one does not."""
    from sverify_duckdb.dialect import DUCKDB

    sql = f"SELECT {DUCKDB.pair('a', 'b')} FROM (SELECT ?::DOUBLE AS a, ?::DOUBLE AS b)"
    got = duckdb.connect().execute(sql, [a, b]).fetchall()[0][0]
    want = _pair(a, b)
    if want is None:
        assert got is None
    else:
        assert got is not None and all(_same(x, y) for x, y in zip(got, want, strict=True))


# -- Renderings reached from DuckDB SQL (the lift), checked through the written plan ------


def _lifted(sql: str, schema: dict[str, str], rows: list[tuple]) -> None:
    """DuckDB's rows of the lifted `sql` over `rows` are the reference's (`Rel.eval`)."""
    from decimal import Decimal

    from sverify_duckdb.sql import lift_duckdb

    names = list(schema)
    arrow = ibis.schema(schema).to_pyarrow()
    con = connect()
    put_table(con, "t", pa.table({n: [r[i] for r in rows] for i, n in enumerate(names)},
                                 schema=arrow))  # fmt: skip
    plan = json.dumps(lift_duckdb(sql, {"t": ibis.schema(schema)}).plan)
    try:
        want = lean_values(json.dumps(inline_tables(json.loads(plan), {"t": rows})))
    except LeanRaised:
        # The reference raises (an overflow at the declared type): so must DuckDB.
        with pytest.raises(duckdb.Error):
            run_plan(con, written_plan(plan), "duckdb")
        return
    got = [tuple(r.values()) for r in run_plan(con, written_plan(plan), "duckdb").to_pylist()]

    def key(r: tuple) -> str:
        return repr(tuple(round(v, 6) if isinstance(v, float) else v for v in r))

    got, want = sorted(got, key=key), sorted(want, key=key)
    assert len(got) == len(want), (got, want)
    for r, w in zip(got, want, strict=True):
        same = all(
            _same(float(a), float(b))
            if isinstance(a, Decimal | float) and isinstance(b, Decimal | float)
            else a == b
            for a, b in zip(r, w, strict=True)
        )
        assert same, (sql, r, w)


def test_list_contains_is_null_for_a_null_needle():
    """`list_contains` (F1): NULL for a NULL needle, also in an empty list, where DuckDB
    2.0.1 gives FALSE (duckdb-list-contains-null); TRUE or FALSE otherwise, a NULL
    element matching nothing."""
    rows = [
        (0, [1, 2], 1), (1, [1, 2], 3), (2, [], None), (3, [1, None], None), (4, None, 1),
        (5, [1, None], 3), (6, [], 1), (7, [None], None), (8, None, None),
    ]  # fmt: skip
    _lifted("SELECT i, list_contains(a, x) AS r FROM t",
            {"i": "int64", "a": "array<int64>", "x": "int64"}, rows)  # fmt: skip


@pytest.mark.parametrize("n", [0, 1, 3, 100])
@pytest.mark.parametrize("start", [-10, -6, -5, -3, -1, 0, 1, 2, 5, 6, 10])
def test_substring_from_any_start(start, n):
    """`substring(s, start, n)` (F5): a negative start counts from the end and a start
    left of the beginning shortens the length, both normalised before DuckDB's own
    `substring` sees them (duckdb-R13), by code points."""
    rows = [(i, s) for i, s in enumerate(["", "abcde", "héllo", "a😀b", None])]
    _lifted(
        f"SELECT i, substring(s, {start}, {n}) AS r FROM t", {"i": "int64", "s": "string"}, rows
    )


_DECIMALS = [None, "0", "-0.01", "0.01", "1.5", "-1.5", "2.25", "99999999.99", "-99999999.99"]


@pytest.mark.parametrize("op", ["=", "<", "<=", ">"])
def test_decimals_at_different_scales_compare_by_value(op):
    """A comparison of decimals at different scales (A1): by value, the integer parts
    split from the fractions (duckdb-decimal-compare-scale)."""
    from decimal import Decimal

    a = [None if v is None else Decimal(v) for v in _DECIMALS]
    b = [None if v is None else Decimal(v).quantize(Decimal("0.00001")) for v in _DECIMALS]
    rows = [(i, x, y) for i, (x, y) in enumerate((x, y) for x in a for y in b)]
    _lifted(f"SELECT i, a {op} b AS r FROM t",
            {"i": "int64", "a": "decimal(10, 2)", "b": "decimal(14, 5)"}, rows)  # fmt: skip


def test_a_decimal_product_is_exact():
    """`*` of decimals (A3): exact, at the scale `s₁ + s₂`, widened to DECIMAL(38, ·) where
    DuckDB's own product type would stop at 18 digits (duckdb-decimal-arith)."""
    from decimal import Decimal

    a = [None if v is None else Decimal(v) for v in _DECIMALS]
    for big in (False, True):
        # A product past DuckDB's DECIMAL(18, 4) raises, on DuckDB as in the reference.
        vals = [v for v in a if big or v is None or abs(v) < 1000]
        rows = [(i, x, y) for i, (x, y) in enumerate((x, y) for x in vals for y in vals)]
        _lifted("SELECT i, a * b AS r FROM t",
                {"i": "int64", "a": "decimal(10, 2)", "b": "decimal(10, 2)"}, rows)  # fmt: skip


def test_a_decimal_to_double_is_the_nearest_double():
    """A decimal to DOUBLE (A4): through its text, the nearest double."""
    from decimal import Decimal

    vals = _DECIMALS + ["0.1", "0.3", "12345678.91", "-0.07"]
    rows = [(i, None if v is None else Decimal(v)) for i, v in enumerate(vals)]
    _lifted("SELECT i, CAST(a AS DOUBLE) AS r FROM t", {"i": "int64", "a": "decimal(10, 2)"}, rows)


# -- Renderings shared with Spark's writer: LIKE, strftime, bucket ------------------------

import datetime as dt  # noqa: E402

_EPOCH = dt.datetime(1970, 1, 1)


def _plain(v: object) -> object:
    if isinstance(v, dt.datetime):
        return (v - _EPOCH) // dt.timedelta(microseconds=1)
    return v


def _ibis_agree(expr: ibis.Table, schema: dict[str, str], rows: list[tuple]) -> None:
    """DuckDB's rows of `expr` over `rows` (table `t`) are the reference's."""
    arrow = ibis.schema(schema).to_pyarrow()
    con = connect()
    put_table(
        con, "t", pa.table({n: [r[i] for r in rows] for i, n in enumerate(schema)}, schema=arrow)
    )
    plan = json.dumps(to_substrait(expr))
    try:
        want = lean_values(json.dumps(inline_tables(json.loads(plan), {"t": rows})))
    except LeanRaised:
        with pytest.raises(duckdb.Error):
            run_plan(con, written_plan(plan), "duckdb")
        return
    got = [
        tuple(map(_plain, r.values()))
        for r in run_plan(con, written_plan(plan), "duckdb").to_pylist()
    ]
    assert sorted(got, key=repr) == sorted(want, key=repr), expr


_LIKE_TEXTS = ["a", "a\\", "a\\\\", "ab", "%", "_", "\\", "\\\\", "a%", "a_b", "", None]


@pytest.mark.parametrize(
    "pattern",
    ["a\\", "a\\\\", "a\\\\\\", "%\\", "\\%", "a_\\", "\\", "\\\\", "a%", "\\_", "%", "a\\_b"],
)
def test_like_with_a_trailing_backslash(pattern):
    """`LIKE … ESCAPE '\\'` (`like_pattern`): a backslash escapes the next character, and a
    trailing one stands for itself, so the writer escapes it, where an engine rejects a
    pattern that ends in an escape."""
    t = ibis.table({"i": "int64", "s": "string"}, name="t")
    rows = list(enumerate(_LIKE_TEXTS))
    _ibis_agree(t.select("i", r=t.s.like(pattern)), {"i": "int64", "s": "string"}, rows)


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
def test_strftime_from_date_parts(fmt):
    """`strftime` (`_Writer.strftime`): each field from `date_part`, padded, `%Y` to four
    digits; NULL for a NULL timestamp whatever the format (#2837)."""
    t = ibis.table({"i": "int64", "ts": "timestamp"}, name="t")
    rows = list(enumerate(_STAMPS))
    _ibis_agree(t.select("i", r=t.ts.strftime(fmt)), {"i": "int64", "ts": "timestamp"}, rows)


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
def test_bucket_from_integer_microseconds(kw):
    """`bucket` (`Time.bucket`, `temporal.py`): the floor of the microseconds since the
    origin to the width, by integer `%`, before and after 1970."""
    t = ibis.table({"i": "int64", "ts": "timestamp"}, name="t")
    rows = list(enumerate(_IN_RANGE))
    _ibis_agree(t.select("i", r=t.ts.bucket(**kw)), {"i": "int64", "ts": "timestamp"}, rows)
