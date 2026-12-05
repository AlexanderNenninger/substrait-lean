"""Which zero `atan2` of a zero gives on Polars's streaming engine (ruling 317).

The reference's `atan2(-0.0, 1.0)` is IEEE's `-0.0`. Each case prints Polars's
result and its sign bit.
"""

import math

import polars as pl

print("polars", pl.__version__)
CASES = [(-0.0, 1.0), (0.0, 1.0), (-1e-300, 1e300), (1.0, -0.0)]
F32 = [(-0.0, 1.0), (0.0, 1.0), (-1e-30, 1e30)]
for dtype, cases in [(pl.Float64, CASES), (pl.Float32, F32)]:
    for y, x in cases:
        lf = pl.LazyFrame({"y": [y], "x": [x]}, schema={"y": dtype, "x": dtype})
        out = lf.select(pl.arctan2(pl.col("y"), pl.col("x"))).collect(engine="streaming")
        r = out.item()
        sign = "-" if math.copysign(1.0, r) < 0 else "+"
        print(f"{dtype} atan2({y!r}, {x!r}) | {r!r} ({sign}) {out.dtypes[0]}")
