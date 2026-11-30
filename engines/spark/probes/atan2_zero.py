"""Which zero `atan2` gives on Spark 4.3.0 (ANSI), for doubles (ruling 317)."""

import math

from pyspark.sql import SparkSession

spark = (
    SparkSession.builder.master("local[1]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
print("spark", spark.version)
for y, x in [
    ("-0.0D", "1.0D"),
    ("0.0D", "1.0D"),
    ("-1e-300D", "1e300D"),
    ("1.0D", "-0.0D"),
    ("-0.0D", "-1.0D"),
]:
    q = f"SELECT atan2({y}, {x}) AS r"
    try:
        (r,) = spark.sql(q).collect()[0]
        print(f"atan2({y}, {x}) | {r!r} sign {math.copysign(1.0, r)}")
    except Exception as e:
        print(f"atan2({y}, {x}) |", type(e).__name__, str(e).splitlines()[0][:100])
# Through a column, so no constant folding.
df = spark.createDataFrame(
    [(-0.0, 1.0), (0.0, 1.0), (-1e-300, 1e300), (1.0, -0.0)], "y double, x double"
)
for y, x, r in df.selectExpr("y", "x", "atan2(y, x) AS r").collect():
    print("column", y, x, repr(r), "sign", math.copysign(1.0, r))
spark.stop()
