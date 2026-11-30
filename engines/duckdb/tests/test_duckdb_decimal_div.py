"""DuckDB's decimal quotient (`decimal_div`, `BinFn.ddiv`): the quotient of a
decimal by an integer rounded half away from zero in HUGEINT steps, against
the reference's `roundDivInt?` over its edge classes (#2844, #2824). Its tail
`(r·f + |n| // 2) // |n|` holds every step of up to 19 places with a divisor
of 64 bits; a wider step, or a decimal divisor of more than 18 digits, is
refused."""

from __future__ import annotations

import json
from decimal import Context
from decimal import Decimal as D

import duckdb
import ibis
import ibis.expr.datatypes as dt
import pytest

from sverify._lean_eval import inline_tables, lean_values
from sverify.engine import written_plan
from sverify.ibis_substrait import to_substrait
from sverify.ibis_substrait.core import DecimalDiv
from sverify.sql import Unsupported
from sverify.sql.core import Dec
from sverify.sql.core._base import to_sql
from sverify_duckdb.dialect import DUCKDB


def _round_div(u: int, n: int) -> int | None:
    """`roundDivInt?` (`core/Sverify/Core/Expr.lean`): `u / n` rounded half
    away from zero, None for `n = 0`."""
    if n == 0:
        return None
    q = (2 * abs(u) + abs(n)) // (2 * abs(n))
    return q if (u < 0) == (n < 0) else -q


WIDE = Context(prec=80)

#: Divisors: ±1, ±2 (exact halves), the bounds of 64 bits, zero.
DIVISORS = [1, -1, 2, -2, 3, -7, 0, 10**18 + 1, 2**63 - 1, -(2**63)]


def _dividends(p: int) -> list[int]:
    """Unscaled dividends of up to `p` digits: zero, both signs, halves, the
    widest, and the largest remainder each divisor leaves (`|n| - 1`)."""
    us = [0, 1, -1, 5, -5, 3, -9, 10 ** (p - 1) + 1, 10**p - 1, -(10**p) + 1]
    return us + [abs(n) - 1 for n in DIVISORS if 0 < abs(n) - 1 < 10**p]


@pytest.mark.parametrize(
    ("p", "s", "k"),
    [
        (34, 0, Dec(38, 4)),  # an AVG's step of 4 places at its widest sum
        (34, 6, Dec(38, 10)),
        (38, 0, Dec(38, 0)),  # 38 digits, no step
        (38, 38, Dec(38, 38)),
        (19, 0, Dec(38, 19)),  # the largest step, 19 places
        (10, 2, Dec(38, 21)),
    ],
)
def test_the_quotient_is_the_references_at_every_edge(p: int, s: int, k: Dec) -> None:
    """Every dividend by every divisor whose quotient fits `k`: `(r·f + |n|/2)
    // |n|` is at most `2⁶³ · 10¹⁹`, within a HUGEINT."""
    con = duckdb.connect()
    f = 10 ** (k.s - s)
    pairs = [(u, n, _round_div(u * f, n)) for u in _dividends(p) for n in DIVISORS]
    pairs = [(u, n, w) for u, n, w in pairs if w is None or abs(w) < 10**k.p]
    for u, n, want in pairs:
        a = DUCKDB.cast(f"'{D(u).scaleb(-s, WIDE):f}'", Dec(p, s))
        got = con.execute(
            f"SELECT {DUCKDB.decimal_div(a, f"CAST('{n}' AS BIGINT)", s, k)}"
        ).fetchone()
        assert got is not None
        assert got[0] == (None if want is None else D(want).scaleb(-k.s, WIDE)), (u, n)


def test_a_wider_step_is_refused() -> None:
    """A step of 20 places would pass a HUGEINT; 19 is the largest test above."""
    with pytest.raises(Unsupported, match="19 places"):
        DUCKDB.decimal_div("a", "n", 0, Dec(38, 20))


def test_a_proved_quotient_at_19_places_runs_where_it_overflowed() -> None:
    """`DecimalDiv` of a `DECIMAL(19, 0)` by a BIGINT at 19 places: the
    reference's quotient, where `2·r·10¹⁹` overflowed a HUGEINT (#2824)."""
    t = ibis.table({"a": "decimal(19, 0)", "i": "int64"}, name="t")
    expr = t.select(r=DecimalDiv(t.a.op(), t.i.op(), dt.Decimal(38, 19)).to_expr())  # type: ignore[abstract]
    plan = written_plan(json.dumps(to_substrait(expr)))
    rows = [(D(2**63 - 2), 2**63 - 1), (D(-(10**19) + 1), -(2**63)), (D(5), -2)]
    con = duckdb.connect()
    con.execute("CREATE TABLE t (a DECIMAL(19, 0), i BIGINT)")
    con.executemany("INSERT INTO t VALUES (?, ?)", rows)
    got = sorted(con.execute(to_sql(plan, DUCKDB)).fetchall())
    assert got == sorted(lean_values(json.dumps(inline_tables(json.loads(plan), {"t": rows}))))


def _by_decimal(p: int) -> str:
    """The SQL of a quotient by a `DECIMAL(p, 0)` divisor."""
    t = ibis.table({"a": "decimal(38, 0)", "b": f"decimal({p}, 0)"}, name="t")
    expr = t.select(r=DecimalDiv(t.a.op(), t.b.op(), dt.Decimal(38, 0)).to_expr())  # type: ignore[abstract]
    return to_sql(written_plan(json.dumps(to_substrait(expr))), DUCKDB)


def test_a_divisor_of_18_digits_runs_at_its_largest() -> None:
    """The widest decimal divisor the writer takes, `DECIMAL(18, 0)`, at its
    largest, with the largest remainder it leaves."""
    n = 10**18 - 1
    con = duckdb.connect()
    con.execute("CREATE TABLE t (a DECIMAL(38, 0), b DECIMAL(18, 0))")
    rows = [(D(10**37 + n - 1), D(n)), (D(-(n - 1)), D(-n)), (D(n // 2), D(n))]
    con.executemany("INSERT INTO t VALUES (?, ?)", rows)
    got = [r[0] for r in con.execute(_by_decimal(18)).fetchall()]
    assert got == [D(q) for a, b in rows if (q := _round_div(int(a), int(b))) is not None]


def test_a_divisor_past_64_bits_is_refused() -> None:
    """A `DECIMAL(19, 0)` can pass 2⁶³; `9·10³⁷ / 9.5·10³⁷` overflowed (#2844)."""
    for p in (19, 38):
        with pytest.raises(Unsupported, match="64 bits"):
            _by_decimal(p)
