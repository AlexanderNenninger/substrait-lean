"""The continuous quantile's differential cases (ruling 319, #2824).

On Spark and Polars the writers take a continuous quantile's neighbours from the
group's sorted values and correct `lo + (hi − lo)·w` between them (#2863). That
they find the right neighbours is trusted (`docs/trusted-base.md`); that the
corrected value is one the reference allows, given those, is proved
(`Shim.quant_diff_guard`). Each engine's test runs these cases, grouped and
ungrouped, and checks the result against the reference's allowed set.

`allowed` states that set as the reference does (`contNeighbours`,
`contAllowedOf`): the non-NULL values in the reference's order (`Value.le`:
`-0.0` and `0.0` tie, NaN last), the neighbours `l` and `h` at the 0-based ranks
⌊(n−1)q⌋ and ⌈(n−1)q⌉, and any value from `l` to `h` in that order; NULL
where no value is left.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from fractions import Fraction
from typing import NamedTuple

import ibis
import pyarrow as pa

NAN = float("nan")


class Case(NamedTuple):
    name: str
    xs: Sequence[float | None]
    q: float


CASES = [
    Case("n=1", [3.0], 0.5),
    Case("n=2", [1.0, 4.0], 0.5),
    Case("n=3, (n-1)q whole", [1.0, 2.0, 4.0], 0.5),
    Case("n=3, (n-1)q not whole", [4.0, 1.0, 2.0], 0.25),
    Case("n=50", [((i * 37) % 50) / 7 for i in range(50)], 0.3),
    Case("q=0", [5.0, -2.0, 3.0], 0.0),
    Case("q=1", [5.0, -2.0, 3.0], 1.0),
    Case("ties at the neighbours", [3.0, 2.0, 2.0, 1.0], 0.5),
    Case("NULLs ignored", [None, 4.0, None, 1.0, 2.0], 0.25),
    Case("both zeros as neighbours", [0.0, -0.0], 0.5),
    Case("zeros among others", [1.0, -0.0, -1.0, 0.0], 0.5),
    Case("a NaN as the upper neighbour", [1.0, NAN], 0.5),
    Case("a NaN past the neighbours", [2.0, NAN, 1.0], 0.25),
    Case("a NaN alone", [NAN], 0.5),
    Case("NULLs only", [None, None], 0.5),
]


def _key(x: float) -> tuple[int, float]:
    """The reference's order on doubles: one zero, NaN after every number."""
    return (1, 0.0) if math.isnan(x) else (0, x + 0.0)


def allowed(xs: Sequence[float | None], q: float, got: float | None) -> bool:
    """Is `got` a value the reference allows for `QUANTILE_CONT(q)` of `xs`?"""
    s = sorted((x for x in xs if x is not None), key=_key)
    if not s:
        return got is None
    if got is None:
        return False
    pos = Fraction(len(s) - 1) * Fraction(str(q))
    lo, hi = s[math.floor(pos)], s[math.ceil(pos)]
    if math.isnan(got):
        return math.isnan(lo) or math.isnan(hi)
    return _key(lo) <= _key(got) <= _key(hi)


def table(cases: Sequence[Case] = CASES) -> pa.Table:
    """Every case's values as one group of `t`, `k` its index."""
    ks = [k for k, c in enumerate(cases) for _ in c.xs]
    xs = [x for c in cases for x in c.xs]
    return pa.table({"k": pa.array(ks, pa.int64()), "x": pa.array(xs, pa.float64())})


T = ibis.table({"k": "int64", "x": "float64"}, name="t")


def grouped(q: float) -> ibis.Table:
    """`QUANTILE_CONT(q)` per group, and the same under a `FILTER` that empties
    every group."""
    return T.group_by("k").aggregate(v=T.x.quantile(q), e=T.x.quantile(q, where=T.k < 0))


def ungrouped(k: int, q: float) -> ibis.Table:
    """`QUANTILE_CONT(q)` of group `k` alone, without a `GROUP BY`."""
    t = T.filter(T.k == k)
    return t.aggregate(v=t.x.quantile(q), e=t.x.quantile(q, where=t.k < 0))
