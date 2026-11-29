"""How many digits Spark counts an integer literal at next to a decimal (ruling 296)."""

import pyspark
from pyspark.sql import SparkSession

EXPRS = ["1 - d", "d * (1 - d)", "100 * d", "d - 1.5", "1 - e", "e * 100", "e - 1.5",
         "d * 1", "e * e", "d + 2147483648", "CAST(1 AS INT) - d", "d * CAST(1 AS INT)",
         "CAST(1 AS BIGINT) - d"]  # fmt: skip
spark = SparkSession.builder.master("local[1]").config("spark.ui.enabled", "false").getOrCreate()
spark.sparkContext.setLogLevel("OFF")
conf = ["spark.sql.ansi.enabled", "spark.sql.legacy.literal.pickMinimumPrecision",
        "spark.sql.decimalOperations.allowPrecisionLoss"]  # fmt: skip
print("pyspark", pyspark.__version__, {k: spark.conf.get(k) for k in conf})
spark.sql(
    "SELECT * FROM VALUES (CAST(12.34 AS DECIMAL(15,2)), CAST(1.5 AS DECIMAL(5,2))),"
    " (CAST(-9999999999999.99 AS DECIMAL(15,2)), NULL) AS v(d, e)"
).createOrReplaceTempView("t")
for e in EXPRS:
    rows = spark.sql(f"SELECT typeof({e}) AS ty, {e} AS r FROM t").collect()
    print(f"{e}: {rows[0]['ty']} {[r['r'] for r in rows]}")
spark.stop()
