"""polars-literal-sign at scale (ruling 367 G2, #3029): `when/then` returns its
branch's bits on frames long enough for multi-row morsels, where polars-zero-add
drops `0.0 + x`. Each thread count runs in a process of its own, since Polars
reads `POLARS_MAX_THREADS` once, at import.

Run with the repository's venv: `python engines/polars/probes/literal_sign_morsels.py`.
For each thread count, engine and frame length, it prints the number of zero results
with the sign bit set: of `0.0 + x` (the literal add, polars-zero-add), and of the
reference-zero helper `pl.when(s == 0.0).then(pl.lit(0.0)).otherwise(s)` over
`x`, over `0.0 + x`, and over a grouped `sum` and `mean` whose groups hold only
`-0.0`. The helper's counts must all be 0.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys

THREADS = (1, 2, 4, 12)
LENGTHS = (6, 300, 900)


def child() -> None:
    import math

    import polars as pl

    def neg(s: pl.Series) -> int:
        return sum(1 for v in s.to_list() if v == 0.0 and math.copysign(1.0, v) < 0)

    def zero(e: pl.Expr) -> pl.Expr:
        return pl.when(e == 0.0).then(pl.lit(0.0)).otherwise(e)

    out: dict = {"polars": pl.__version__, "threads": pl.thread_pool_size(), "runs": []}
    for n in LENGTHS:
        # Every third row is 1.0, the rest -0.0: the groups of the other two rows
        # hold only -0.0.
        xs = [1.0 if i % 3 == 0 else -0.0 for i in range(n)]
        lf = pl.LazyFrame(
            {"g": [i // 3 for i in range(n)], "h": [i % 3 == 0 for i in range(n)], "x": xs}
        )
        add = pl.lit(0.0) + pl.col("x")
        for engine in ("in-memory", "streaming"):
            row = lf.select(add=add, zero_x=zero(pl.col("x")), zero_add=zero(add)).collect(
                engine=engine
            )
            grouped = (
                lf.filter(~pl.col("h"))
                .group_by("g")
                .agg(s=pl.col("x").sum(), m=pl.col("x").mean())
                .with_columns(zero_s=zero(pl.col("s")), zero_m=zero(pl.col("m")))
                .collect(engine=engine)
            )
            out["runs"].append(
                {
                    "rows": n,
                    "engine": engine,
                    "add_negative": neg(row["add"]),
                    "zero_x_negative": neg(row["zero_x"]),
                    "zero_add_negative": neg(row["zero_add"]),
                    "group_sum_negative": neg(grouped["s"]),
                    "group_mean_negative": neg(grouped["m"]),
                    "zero_sum_negative": neg(grouped["zero_s"]),
                    "zero_mean_negative": neg(grouped["zero_m"]),
                    "groups": grouped.height,
                }
            )
    print(json.dumps(out))


def main() -> None:
    flips = 0
    for t in THREADS:
        env = {**os.environ, "POLARS_MAX_THREADS": str(t)}
        res = subprocess.run(
            [sys.executable, __file__, "--child"],
            env=env,
            capture_output=True,
            text=True,
            check=True,
            encoding="utf-8",
        )
        out = json.loads(res.stdout)
        for r in out["runs"]:
            helper = r["zero_x_negative"] + r["zero_add_negative"]
            helper += r["zero_sum_negative"] + r["zero_mean_negative"]
            flips += helper
            print(
                f"polars {out['polars']} threads {out['threads']} {r['engine']:9} "
                f"rows {r['rows']:3}: 0.0 + x negative {r['add_negative']:3}, group "
                f"sum/mean negative {r['group_sum_negative']}/{r['group_mean_negative']} "
                f"of {r['groups']}, helper negative {helper}"
            )
    print("helper flips:", flips)


if __name__ == "__main__":
    child() if "--child" in sys.argv else main()
