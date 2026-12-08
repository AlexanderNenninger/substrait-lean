"""`pl.concat_list` of scalar elements, the writer's `[a, b, …]` (#2540, ruling 372,
polars-list-constructor): NULL elements in first, middle and last place, one element,
and doubles with NaN and -0.0, in a `select` and a `group_by().agg()`, in-memory and
streaming. Prints one line per case."""

import math

import polars as pl

CASES = {
    "int, no NULL": [1, 2, 3],
    "int, NULL first": [None, 2, 3],
    "int, NULL middle": [1, None, 3],
    "int, NULL last": [1, 2, None],
    "int, all NULL": [None, None],
    "int, one element": [7],
    "int, one NULL": [None],
    "double, NaN and -0.0": [math.nan, -0.0, 0.0, math.inf],
    "double, NULL and NaN": [None, math.nan, 1.5],
}


def show(rows) -> str:
    return repr(rows).replace("-0.0", "-0.0")


for engine in ("in-memory", "streaming"):
    for name, vals in CASES.items():
        dtype = pl.Float64 if any(isinstance(v, float) for v in vals) else pl.Int64
        elems = [pl.lit(v, dtype) for v in vals]
        sel = pl.DataFrame({"g": [1]}).lazy().select(pl.concat_list(elems).alias("l"))
        # Aggregated elements, as the quantile of several fractions writes them.
        cols = {f"c{i}": [v] for i, v in enumerate(vals)}
        agg = (
            pl.DataFrame({"g": [1], **{k: pl.Series(k, v, dtype) for k, v in cols.items()}})
            .lazy()
            .group_by("g")
            .agg(pl.concat_list([pl.col(k).first() for k in cols]).alias("l"))
        )
        out = [
            q.collect(engine="streaming" if engine == "streaming" else "in-memory")
            for q in (sel, agg)
        ]
        print(
            f"{engine:9} {name:22} select={out[0]['l'].to_list()} agg={out[1]['l'].to_list()}"
            f" dtype={out[0].schema['l']}"
        )
