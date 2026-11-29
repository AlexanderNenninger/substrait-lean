"""MIN and MAX of lists and structs on Polars 2.1.0, in memory and streaming: where a
NULL element (or field) sorts, against the reference's GREATEST at agg.order."""

import polars as pl

print("polars", pl.__version__)
cases = {
    "list, NULL element vs 2": pl.DataFrame({"g": [1, 1], "x": [[1, None], [1, 2]]}),
    "list, NULL element vs 0": pl.DataFrame({"g": [1, 1], "x": [[1, None], [1, 0]]}),
    "struct, NULL field vs 2": pl.DataFrame(
        {"g": [1, 1], "x": [{"a": 1, "b": None}, {"a": 1, "b": 2}]}
    ),
}
for name, df in cases.items():
    for eng in ("in-memory", "streaming"):
        for label, agg in (("min", pl.col("x").min()), ("max", pl.col("x").max())):
            for shape in ("ungrouped", "grouped"):
                lf = df.lazy()
                q = lf.select(agg) if shape == "ungrouped" else lf.group_by("g").agg(agg)
                try:
                    out = q.collect(engine=eng)["x"].to_list()
                except Exception as e:
                    out = f"{type(e).__name__}: {str(e).splitlines()[0][:90]}"
                print(f"{name} | {eng} | {label} | {shape} | {out}")
