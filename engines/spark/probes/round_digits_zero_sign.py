"""Spark 4.3.0 under ANSI: the zero sign of its own `round(x, d)` and of sverify's
rendering (`SparkDialect.float_round_to`) on a DOUBLE column (ruling 292, G1 and G5).

Run: python round_digits_zero_sign.py

At ruling 292's inputs (-0.0, 2), (-0.004, 2), (-4.0, -1) and (0.0, 2), and at (-0.4, 0),
(-0.0, -1), (-0.0, -1000) and (-42.0, -1000). Then `round(x)` and `bround(x)` and their
renderings (`float_round`, `float_round_even`) at -0.0, 0.0, -0.4, -0.5 and -1e-300 (#2685).
The sign is read with `math.copysign`."""

import math

from pyspark.sql import SparkSession

from sverify_spark.dialect import SparkDialect

CASES = [
    (-0.0, 2),
    (-0.004, 2),
    (-4.0, -1),
    (0.0, 2),
    (-0.4, 0),
    (-0.0, -1),
    (-0.0, -1000),
    (-42.0, -1000),
]
ZERO_DIGITS = [-0.0, 0.0, -0.4, -0.5, -1e-300]


def show(v: object) -> str:
    if isinstance(v, float):
        return f"{v!r} ({'-' if math.copysign(1.0, v) < 0 else '+'})"
    return repr(v)


def main() -> None:
    spark = (
        SparkSession.builder.master("local[1]")
        .config("spark.sql.ansi.enabled", "true")
        .config("spark.ui.enabled", "false")
        .getOrCreate()
    )
    d = SparkDialect(name="Spark")
    print("spark", spark.version)
    for x, k in CASES:
        spark.createDataFrame([(x,)], "x double").createOrReplaceTempView("t")
        native = spark.sql(f"SELECT round(x, {k}) AS c FROM t").collect()[0][0]
        written = spark.sql(f"SELECT {d.float_round_to('x', k)} AS c FROM t").collect()[0][0]
        print(f"round({x!r}, {k}): native {show(native)}, written {show(written)}")
    for x in ZERO_DIGITS:
        spark.createDataFrame([(x,)], "x double").createOrReplaceTempView("t")
        for f, w in (("round", d.float_round("x")), ("bround", d.float_round_even("x"))):
            native = spark.sql(f"SELECT {f}(x) AS c FROM t").collect()[0][0]
            written = spark.sql(f"SELECT {w} AS c FROM t").collect()[0][0]
            print(f"{f}({x!r}): native {show(native)}, written {show(written)}")
    spark.stop()


if __name__ == "__main__":
    main()
