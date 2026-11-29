"""How many digits Polars counts an integer literal at next to a decimal (ruling 296)."""

from decimal import Decimal as D

import polars as pl

print("polars", pl.__version__)
lf = pl.LazyFrame(
    {"d": [D("12.34"), D("-9999999999999.99")], "e": [D("1.50"), None]},
    schema={"d": pl.Decimal(15, 2), "e": pl.Decimal(5, 2)},
)
d, e, one = pl.col("d"), pl.col("e"), pl.lit(1)
EXPRS = {
    "1 - d": one - d,
    "d * (1 - d)": d * (one - d),
    "100 * d": pl.lit(100) * d,
    "d - 1.5 (a decimal literal)": d - pl.lit(D("1.5")),
    "d - 1.5 (a float literal)": d - pl.lit(1.5),
    "1 - e": one - e,
    "e * 100": e * 100,
    "e - 1.5 (a decimal literal)": e - pl.lit(D("1.5")),
    "e * e": e * e,
    "d + 2147483648": d + pl.lit(2147483648),
    "1 (Int8) - d": pl.lit(1, pl.Int8) - d,
}
for name, x in EXPRS.items():
    for engine in ("in-memory", "streaming"):
        out = lf.select(r=x).collect(engine=engine)
        print(f"{name} [{engine}]: {out.schema['r']} {out['r'].to_list()}")
