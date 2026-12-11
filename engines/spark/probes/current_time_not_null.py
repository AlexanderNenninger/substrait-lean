"""Spark 4.3.0 (sverify's session settings): `current_timestamp()`, `now()`, `current_date()` and
`curdate()` are never NULL, in a plain select, over many partitions and in a subquery
(spark-current-timestamp-per-query, #3256, ruling 395 W5).

Run: `uv run --with 'pyspark==4.3.0' python engines/spark/probes/current_time_not_null.py`.
"""

# ruff: noqa: E501
from pyspark.sql import SparkSession

spark = (
    SparkSession.builder.master("local[4]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.sql.session.timeZone", "UTC")
    .config("spark.sql.timestampType", "TIMESTAMP_NTZ")
    .config("spark.sql.shuffle.partitions", "16")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
print("spark", spark.version)
QUERIES = {
    "plain": "SELECT current_timestamp() IS NULL, now() IS NULL, current_date() IS NULL, curdate() IS NULL",
    "types": "SELECT typeof(current_timestamp()), typeof(current_date())",
    "20M rows": "SELECT count(*) FROM range(0, 20000000, 1, 64) WHERE current_timestamp() IS NULL OR current_date() IS NULL",
    "subquery": "SELECT (SELECT current_timestamp() IS NULL), (SELECT current_date() IS NULL FROM range(3) LIMIT 1)",
}
for name, q in QUERIES.items():
    print(f"{name} | {[tuple(r) for r in spark.sql(q).collect()]}")
