"""The sign of a zero result on Polars's streaming engine, by morsel length (ruling 300).

Run: python zero_sign_morsels.py

For each operation on a column of N rows that alternates -0.0 and 0.0 (N = 1, 2, 4, 10,
100, 6000), on the in-memory and the streaming engine, twice each, the count of negative
zeros in the result and the count IEEE's operation gives. An operation whose count differs
from IEEE's, or from run to run, depends on Polars's literal kernels or its morsels.
"""

import math

import polars as pl

LENGTHS = (1, 2, 4, 10, 100, 6000)
x = pl.col("x")
y = pl.col("y")
OPS = {
    "x + 0.0": (x + 0.0, lambda a, b: a + 0.0),
    "x - 0.0": (x - 0.0, lambda a, b: a - 0.0),
    "x - (-0.0)": (x - (-0.0), lambda a, b: a - (-0.0)),
    "0.0 - x": (0.0 - x, lambda a, b: 0.0 - a),
    "x + y": (x + y, lambda a, b: a + b),
    "x - y": (x - y, lambda a, b: a - b),
    "x * -1.0": (x * -1.0, lambda a, b: a * -1.0),
    "-x": (-x, lambda a, b: -a),
    "x / 3.0": (x / 3.0, lambda a, b: a / 3.0),
    "x / -3.0": (x / -3.0, lambda a, b: a / -3.0),
    "x ** 0.5": (x.pow(0.5), lambda a, b: math.pow(a, 0.5)),
    "x ** 2.0": (x.pow(2.0), lambda a, b: math.pow(a, 2.0)),
    "sqrt(x)": (x.sqrt(), lambda a, b: math.sqrt(a)),
}


def negative(v: float) -> bool:
    return v == 0.0 and math.copysign(1.0, v) < 0


def main() -> None:
    print("polars", pl.__version__, "threads", pl.thread_pool_size())
    print("| op | rows | IEEE | in-memory | streaming, run 1 | streaming, run 2 |")
    print("|---|---|---|---|---|---|")
    for name, (expr, ieee) in OPS.items():
        for n in LENGTHS:
            xs = [-0.0 if i % 2 == 0 else 0.0 for i in range(n)]
            ys = [0.0 if i % 4 < 2 else -0.0 for i in range(n)]
            lf = pl.LazyFrame({"x": xs, "y": ys}, schema={"x": pl.Float64, "y": pl.Float64})
            want = sum(negative(ieee(a, b)) for a, b in zip(xs, ys, strict=True))
            got = [
                sum(map(negative, lf.select(expr.alias("r")).collect(engine=e)["r"].to_list()))
                for e in ("in-memory", "streaming", "streaming")
            ]
            print(f"| `{name}` | {n} | {want} | {got[0]} | {got[1]} | {got[2]} |")


if __name__ == "__main__":
    main()
