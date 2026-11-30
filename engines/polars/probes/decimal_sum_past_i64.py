"""Polars's decimal `SUM` past 64 bits unscaled, in memory and streaming (ruling 311).

Run: python decimal_sum_past_i64.py

A `Decimal(15, 2)` column of 40,001 values whose sum, and each of two groups' sums, is past
2^63 unscaled: the result's type, its value, and whether it is the exact sum.
"""

from decimal import Decimal

import polars as pl

print("polars", pl.__version__)
big = Decimal("9999999999999.99")  # DECIMAL(15, 2)'s largest value, 10^15 - 1 unscaled
n = 40_000
vals = [big] * n + [Decimal("-0.01")]
lf = pl.LazyFrame(
    {"g": [i % 2 for i in range(n + 1)], "d": vals},
    schema={"g": pl.Int64, "d": pl.Decimal(15, 2)},
)
want = sum(vals)
wants = [sum(v for i, v in enumerate(vals) if i % 2 == k) for k in (0, 1)]
print("unscaled", int(want * 100), "past 2^63:", int(want * 100) > 2**63)
for e in ("in-memory", "streaming"):
    out = lf.select(pl.col("d").sum()).collect(engine=e)
    print(e, "ungrouped", out.schema["d"], out["d"][0], out["d"][0] == want)
    g = lf.group_by("g").agg(pl.col("d").sum()).sort("g").collect(engine=e)
    print(e, "grouped", g.schema["d"], list(g["d"]), list(g["d"]) == wants)
