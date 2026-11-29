"""Polars gives the same sign of zero on every run (ruling 291, `docs/trusted-base.md`).

The rerun statements of Polars's `zero_sign` rows say "exact": its lowering writes
`shims.ieee_zero_sum`, `shims.ieee_zero_power` and `canon` before `fmin`/`fmax` on every
plan, whatever the lenses. Without them, the streaming engine's literal kernels give
`-0.0 + 0.0` as `-0.0` in a morsel of two rows or more and IEEE's `0.0` in a morsel of one
(polars-zero-sign-streaming), and `MIN`/`MAX` return the zero they meet first
(polars-min-max-zero). These tests run the plans on Polars's streaming engine over 128 rows,
at several morsel sizes and twice each, and read each zero by its sign.
"""

from __future__ import annotations

import math

import ibis
import pyarrow as pa
import pytest
from ibis import _

import sverify as sv

pl = pytest.importorskip("polars")

N = 128
NEG, POS = -0.0, 0.0
# Morsels of one row, of a few rows, and Polars's default.
CHUNKS = (1, 2, 7, 64, None)
# Each group `k` holds a `-0.0` and a `0.0`, in one order for even `k` and the other for odd
# `k`, so a `MIN` or `MAX` meets either zero first.
KS = [i // 2 for i in range(N)]
XS = [NEG if (i // 2) % 2 == i % 2 else POS for i in range(N)]


def _sign(v: float | None) -> object:
    """A double with the sign of a zero: `-0.0` and `0.0` differ."""
    return (v, math.copysign(1.0, v)) if v == 0 else v


@pytest.fixture
def con() -> sv.engine.Connection:
    c = sv.connect()
    c.put("t", pa.table({"k": KS, "x": XS}))
    return c


def _by_group(rows) -> tuple[object, ...]:
    """Each group's values by sign, in `k` order: a group's rows have no order."""
    return tuple(sorted((k, _sign(v)) for k, v in rows))


def _runs(con, expr, column: str) -> set[tuple[object, ...]]:
    """The column's values by sign, per group, on each morsel size, twice."""
    report = sv.verify(expr, requires={"t": [_.x.between(-10, 10), sv.max_rows(N)]})
    assert report.verdict in (sv.Verdict.PROVED, sv.Verdict.PROVED_WITH_CHECKS), report.details()
    seen = set()
    for chunk in CHUNKS:
        for _run in range(2):
            with pl.Config(streaming_chunk_size=chunk):
                out = report.run(con, "polars").to_pydict()
            seen.add(_by_group(zip(out["k"], out[column], strict=True)))
    return seen


T = ibis.table({"k": "int64", "x": "float64"}, name="t")


@pytest.mark.parametrize(
    ("expr", "want"),
    [
        # IEEE: `-0.0 + 0.0` and `0.0 + 0.0` are `0.0`; the literal kernel keeps `-0.0`.
        (T.select(T.k, v=T.x + 0.0), lambda x: 0.0),
        # IEEE: `0.0 - (-0.0)` is `0.0`, `0.0 - 0.0` is `0.0`; the shortcut `-x` gives `-0.0`.
        (T.select(T.k, v=0.0 - T.x), lambda x: 0.0),
        # IEEE: `x - 0.0` keeps `x`'s zero.
        (T.select(T.k, v=T.x - 0.0), lambda x: x),
        # libm: `(-0.0) ** 2.0` is `0.0`, `(-0.0) ** 3.0` is `-0.0`.
        (T.select(T.k, v=T.x**2.0), lambda x: 0.0),
        (T.select(T.k, v=T.x**3.0), lambda x: x),
    ],
    ids=["x + 0.0", "0.0 - x", "x - 0.0", "x ** 2.0", "x ** 3.0"],
)
def test_arithmetic_with_a_literal_gives_one_zero_sign(con, expr, want) -> None:
    expected = _by_group((k, math.copysign(0.0, want(x))) for k, x in zip(KS, XS, strict=True))
    seen = _runs(con, expr, "v")
    assert len(seen) == 1, f"{len(seen)} different results across morsel sizes and runs"
    assert seen == {expected}


@pytest.mark.parametrize("agg", ["min", "max"])
def test_min_and_max_of_mixed_zeros_give_one_zero(con, agg) -> None:
    """Every group holds both zeros, in both orders; every run gives `0.0` for each."""
    expr = T.group_by("k").aggregate(m=getattr(T.x, agg)())
    seen = _runs(con, expr, "m")
    assert seen == {_by_group((k, 0.0) for k in range(N // 2))}
