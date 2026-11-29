"""The Ibis frontend refines Ibis on DuckDB (D74): random expressions over random tables
with NULLs and edge values, where the reference gives a value, give Ibis's DuckDB backend's
value too, on Lean and on DuckDB running the written plan.

A seeded, small differential: a plan the checker refuses, or one the reference raises on
(D74 lets Ibis give a value there), is skipped. The expressions leave out exactly D74's two
listed exceptions: no cast of a double or decimal to an integer (R9, D54), and `//` only of
operands below 2⁵³ in magnitude (ruling 294), which a test of its own covers at the edge."""

import datetime as dt
import json
import math
import random
import subprocess
from decimal import Decimal as D
from typing import Any

import duckdb
import ibis
import pyarrow as pa
import pytest

from sverify._lean_eval import LeanRaised
from sverify.engine import written_plan
from sverify.ibis_substrait import to_substrait_json
from sverify.plan_json import Unsupported
from sverify.testing import inline_tables, lean_values
from sverify_dev import slt
from sverify_duckdb import engine as duckdb_engine

pytestmark = pytest.mark.backend("duckdb")

#: How many random expressions the test draws.
CASES = 100


def _table(rng: random.Random) -> pa.Table:
    def pick(edge, gen):
        return [
            None if rng.random() < 0.15 else rng.choice(edge) if rng.random() < 0.4 else gen()
            for _ in range(7)
        ]

    return pa.table(
        {
            "g": pa.array(pick([0, 1], lambda: rng.randint(0, 2)), pa.int64()),
            "i": pa.array(
                pick([0, 1, -1, 2**53 + 1, -(2**63)], lambda: rng.randint(-1000, 1000)), pa.int64()
            ),
            "x": pa.array(
                pick([0.0, -0.0, 1.5, math.nan, math.inf], lambda: rng.uniform(-100, 100))
            ),
            "d": pa.array(
                [
                    None if v is None else D(f"{v}e-2")
                    for v in pick([0, 1, -1, 10**9 - 1], lambda: rng.randint(-9999, 9999))
                ],
                pa.decimal128(10, 2),
            ),
            "s": pa.array(pick(["", "a", "héllo", " b "], lambda: rng.choice(["ab", "xyz", "l"]))),
            "t": pa.array(
                [
                    None if v is None else dt.date(1970, 1, 1) + dt.timedelta(days=v)
                    for v in pick([0, -719162, 2932800], lambda: rng.randint(-20000, 20000))
                ],
                pa.date32(),
            ),
            "b": pa.array(pick([True, False], lambda: rng.random() < 0.5)),
        }
    )


T = ibis.table(ibis.Schema.from_pyarrow(_table(random.Random(0)).schema), name="t")


def _expr(rng: random.Random, ty: str, depth: int) -> Any:
    col = {"int": T.i, "dbl": T.x, "dec": T.d, "str": T.s, "date": T.t, "bool": T.b}
    if depth == 0 or rng.random() < 0.3:
        return col[ty]

    def a(t: str = ty) -> Any:
        return _expr(rng, t, depth - 1)

    rules = {
        "int": [
            lambda: a() + a(),
            lambda: a() - a(),
            lambda: a() * 2,
            lambda: (a() % 1000) // (a() % 7),
            lambda: a() % 3,
            lambda: -a(),
            lambda: a().abs(),
            lambda: a().fill_null(0),
            lambda: ibis.ifelse(a("bool"), a(), a()),
            lambda: a("str").length(),
            lambda: a("str").find("a"),
            lambda: a("date").year(),
            lambda: a("date").day_of_week.index(),
            lambda: a("str").find_in_set(["a", "ab"]),
        ],
        "dbl": [
            lambda: a() + a(),
            lambda: a() * a(),
            lambda: a().abs(),
            lambda: a().round(1),
            lambda: a("dec").cast("float64"),
            lambda: a().fill_null(0.0),
            lambda: ibis.least(a(), a()),
        ],
        "dec": [
            lambda: a() + a(),
            lambda: a() - a(),
            lambda: -a(),
            lambda: a().abs(),
            lambda: a().fill_null(D("0.00")),
            lambda: ibis.ifelse(a("bool"), a(), a()),
        ],
        "str": [
            lambda: a().upper(),
            lambda: a().strip(),
            lambda: a().substr(1, 2),
            lambda: a() + a(),
            lambda: a().lpad(4, "*"),
            lambda: a().right(2),
            lambda: a().fill_null("n"),
        ],
        "date": [
            lambda: a() + ibis.interval(days=31),
            lambda: a().truncate("M"),
            lambda: a().fill_null(ibis.date(2000, 1, 1)),
        ],
        "bool": [
            lambda: a("int") < a("int"),
            lambda: a("dec") == a("dec"),
            lambda: a("str") == a("str"),
            lambda: a("int").isin([0, 1]),
            lambda: a("dbl").isnan(),
            lambda: ~a("dbl").isnan(),
            lambda: a("int").isnull(),
            lambda: ~a(),
            lambda: a() & a(),
            lambda: a() | a(),
            lambda: a("str").contains("a"),
            lambda: a("str").like("a%"),
        ],
    }
    return rng.choice(rules[ty])()


def _shape(rng: random.Random) -> Any:
    ty = rng.choice(["int", "dbl", "dec", "str", "date", "bool"])
    e = _expr(rng, ty, rng.randint(1, 3))
    k = rng.random()
    if k < 0.5:
        return T.select(r=e)
    if k < 0.7:
        return T.filter(_expr(rng, "bool", 2)).select("g")
    agg = rng.choice(["count", "min", "max"] + (["sum"] if ty in ("int", "dec") else []))
    return T.group_by("g").aggregate(r=getattr(e, agg)())


def _rows(t: pa.Table) -> list[tuple]:
    return [tuple(r.values()) for r in t.to_pylist()]


def _key(v: object) -> tuple:
    if v is None:
        return (0,)
    if isinstance(v, float) and math.isnan(v):
        return (1,)
    if isinstance(v, float | D) and not isinstance(v, bool):
        return (2, round(float(v), 6) + 0.0)
    if isinstance(v, dt.date):
        return (
            3,
            dt.datetime(v.year, v.month, v.day).isoformat()
            if not isinstance(v, dt.datetime)
            else v.isoformat(),
        )
    return (4, repr(v))


def _bag(rows: list[tuple]) -> list[tuple]:
    return sorted((tuple(_key(v) for v in r) for r in rows), key=repr)


@pytest.mark.parametrize("seed", range(CASES))
def test_the_ibis_frontend_gives_ibis_on_duckdbs_values(seed):
    rng = random.Random(seed)
    try:
        expr = _shape(rng)
    except Exception:  # noqa: BLE001 - Ibis itself refuses the combination
        pytest.skip("Ibis builds no such expression")
    data = _table(random.Random(10_000 + seed))
    con = duckdb.connect()
    con.register("t", data)
    try:
        want = _rows(ibis.duckdb.from_connection(con).to_pyarrow(expr))
    except (duckdb.Error, OverflowError):
        pytest.skip("Ibis on DuckDB raises, or gives a date past Python's")
    try:
        plan = to_substrait_json(expr)
        lean = _rows(
            slt._as_table(
                lean_values(json.dumps(inline_tables(json.loads(plan), {"t": _rows(data)}))),
                expr.schema().to_pyarrow(),
            )
        )
    except (Unsupported, LeanRaised, subprocess.CalledProcessError):
        pytest.skip("refused, or the reference raises")
    assert _bag(lean) == _bag(want), ibis.to_sql(expr, dialect="duckdb")
    ran = _rows(duckdb_engine.run(written_plan(plan), {"t": data}))
    assert _bag(ran) == _bag(want), ibis.to_sql(expr, dialect="duckdb")


def test_isnan_of_null_is_null_as_on_ibis_duckdb():
    """`isnan()` of NULL is NULL, as Ibis on DuckDB computes it, so `~isnan()` drops the
    NULL rows a filter on it drops there (D74)."""
    data = pa.table({"x": [1.5, math.nan, None, -0.0]})
    t = ibis.table({"x": "float64"}, name="t")
    con = duckdb.connect()
    con.register("t", data)
    for expr in (t.select(r=t.x.isnan()), t.filter(~t.x.isnan()).select("x")):
        want = _rows(ibis.duckdb.from_connection(con).to_pyarrow(expr))
        plan = to_substrait_json(expr)
        lean = lean_values(json.dumps(inline_tables(json.loads(plan), {"t": _rows(data)})))
        assert _bag(lean) == _bag(want)
    assert _bag(want) == _bag([(1.5,), (-0.0,)])


def test_an_isnan_contract_on_a_nullable_column_names_the_spelling():
    """A NULL makes `~_.v.isnan()` NULL, so on a column that may be NULL it is not
    proved, and the report says how to write it; that spelling is proved."""
    from ibis import _

    import sverify as sv

    c = sv.connect()
    c.put("m", pa.table({"v": [1.0, None, 0.5]}))
    m = c.table("m")
    report = sv.verify(m.select("v"), ensures=[~_.v.isnan()])
    (unproved,) = report.unproved
    assert "`(~_.v.isnan()).fill_null(True)`" in unproved.why
    kept = m.filter((~m.v.isnan()).fill_null(True)).select("v")
    assert sv.verify(kept, ensures=[(~_.v.isnan()).fill_null(True)]).verdict == sv.Verdict.PROVED


def test_floor_division_is_ibis_on_duckdbs_below_two_to_the_53_and_exact_past_it():
    """D74's `//` exception (ruling 294): Ibis on DuckDB divides in doubles, so it agrees
    with the exact floor wherever both operands are below 2⁵³ in magnitude and may round
    where one is at or past it, as `2⁵³ // (2⁵³ + 1)` shows; the frontend is exact."""
    edge = [2**53 - 1, 2**53, 2**53 + 1]
    edge += [-v for v in edge]
    rows = [(a, b) for a in edge for b in (1, 3, -7)]
    rows += [(a, b) for a in (1, 3, -7) for b in edge] + [(a, b) for a in edge for b in edge]
    data = pa.table({"a": pa.array([r[0] for r in rows]), "b": pa.array([r[1] for r in rows])})
    t = ibis.table({"a": "int64", "b": "int64"}, name="t")
    expr = t.select(r=t.a // t.b)
    con = duckdb.connect()
    con.register("t", data)
    ibis_r = [r[0] for r in _rows(ibis.duckdb.from_connection(con).to_pyarrow(expr))]
    plan = json.loads(to_substrait_json(expr))
    lean = [r[0] for r in lean_values(json.dumps(inline_tables(plan, {"t": rows})))]
    assert lean == [a // b for a, b in rows]
    small = [i for i, (a, b) in enumerate(rows) if abs(a) < 2**53 and abs(b) < 2**53]
    assert [ibis_r[i] for i in small] == [lean[i] for i in small]
    assert ibis_r[rows.index((2**53, 2**53 + 1))] == 1 and lean[rows.index((2**53, 2**53 + 1))] == 0
