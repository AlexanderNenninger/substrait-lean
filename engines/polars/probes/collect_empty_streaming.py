"""A list aggregate of no values, and of NULLs, on Polars's streaming engine (rulings 316, 330).

The reference's `array_agg` of no values is NULL. Each case prints the rows Polars
gives: over no rows, over NULLs only, grouped, and with a filter that keeps nothing.
"""

import polars as pl

print("polars", pl.__version__)
lf = pl.LazyFrame({"g": [1, 1, 2], "x": [None, None, 5]}, schema={"g": pl.Int64, "x": pl.Int64})
CASES = {
    "implode, no rows": lf.filter(pl.col("x") > 9).select(pl.col("x").implode()),
    "implode, NULLs dropped": lf.filter(pl.col("g") == 1).select(
        pl.col("x").drop_nulls().implode()
    ),
    "group_by, NULLs dropped": lf.group_by("g").agg(pl.col("x").drop_nulls()).sort("g"),
    "implode, NULLs kept": lf.filter(pl.col("g") == 1).select(pl.col("x").implode()),
    "group_by, NULLs kept": lf.group_by("g").agg(pl.col("x")).sort("g"),
    "group_by, filter keeps none": lf.group_by("g")
    .agg(pl.col("x").filter(pl.col("x") > 9))
    .sort("g"),
}
for name, q in CASES.items():
    print(name, "|", q.collect(engine="streaming").rows())
