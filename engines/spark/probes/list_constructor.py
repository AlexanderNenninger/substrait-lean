"""Spark's `array(...)`, the writer's `[a, b, …]` (#2540, ruling 372,
spark-list-constructor): NULL elements in first, middle and last place, one element,
and doubles with NaN and -0.0, over literals and over aggregates. Prints one line per
case."""

import math

from pyspark.sql import SparkSession

spark = SparkSession.builder.master("local[1]").config("spark.ui.enabled", "false").getOrCreate()
CASES = {
    "int, no NULL": ("bigint", [1, 2, 3]),
    "int, NULL first": ("bigint", [None, 2, 3]),
    "int, NULL middle": ("bigint", [1, None, 3]),
    "int, NULL last": ("bigint", [1, 2, None]),
    "int, all NULL": ("bigint", [None, None]),
    "int, one element": ("bigint", [7]),
    "int, one NULL": ("bigint", [None]),
    "double, NaN and -0.0": ("double", [math.nan, -0.0, 0.0, math.inf]),
    "double, NULL and NaN": ("double", [None, math.nan, 1.5]),
}


def lit(v, t) -> str:
    if v is None:
        return f"CAST(NULL AS {t})"
    if isinstance(v, float) and math.isnan(v):
        return "CAST('NaN' AS double)"
    if isinstance(v, float) and math.isinf(v):
        return "CAST('Infinity' AS double)"
    if isinstance(v, float) and v == 0 and math.copysign(1, v) < 0:
        return "-CAST(0.0 AS double)"
    return f"CAST({v!r} AS {t})"


for name, (t, vals) in CASES.items():
    items = ", ".join(lit(v, t) for v in vals)
    sel = spark.sql(f"SELECT array({items}) AS l").collect()[0]["l"]
    cols = ", ".join(f"{lit(v, t)} AS c{i}" for i, v in enumerate(vals))
    agg_items = ", ".join(f"first(c{i})" for i in range(len(vals)))
    agg = spark.sql(
        f"SELECT array({agg_items}) AS l FROM (SELECT 1 AS g, {cols}) GROUP BY g"
    ).collect()[0]["l"]
    print(f"{name:22} select={sel} agg={agg}")
