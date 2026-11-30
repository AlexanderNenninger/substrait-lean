"""Which zero `atan2` of a zero gives on Polars's streaming engine (ruling 317).

The reference's `atan2(-0.0, 1.0)` is IEEE's `-0.0`. Each case prints Polars's
result and its sign bit.
"""

import math

import polars as pl

print("polars", pl.__version__)
for y, x in [(-0.0, 1.0), (0.0, 1.0), (-1e-300, 1e300), (1.0, -0.0)]:
    lf = pl.LazyFrame({"y": [y], "x": [x]})
    r = lf.select(pl.arctan2(pl.col("y"), pl.col("x"))).collect(engine="streaming").item()
    print(f"atan2({y!r}, {x!r}) | {r!r} ({'-' if math.copysign(1.0, r) < 0 else '+'})")
