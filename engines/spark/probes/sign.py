# ruff: noqa: E501
"""Spark 4.3.0 (sverify's session settings): `sign(x)` and `signum(x)` of a `DOUBLE`
and of a `BIGINT`: the result type, the value at NaN, ±inf, ±0.0 and NULL
(spark-sign, #3259).

Run: `uv run --with 'pyspark==4.3.0' python engines/spark/probes/sign.py`.
"""

from pyspark.sql import SparkSession

spark = (
    SparkSession.builder.master("local[2]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.sql.session.timeZone", "UTC")
    .config("spark.sql.timestampType", "TIMESTAMP_NTZ")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
print("spark", spark.version)
VALUES = "cast('NaN' as double), cast('Infinity' as double), cast('-Infinity' as double), 0.0D, -0.0D, 1.5D, -1.5D, 4.9E-324D, -4.9E-324D, cast(null as double)"
QUERIES = {
    "typeof double": "SELECT typeof(sign(1.5D)), typeof(signum(1.5D)), typeof(sign(cast(1 as bigint))), typeof(sign(1))",
    "sign of doubles": f"SELECT sign(x) FROM VALUES ({VALUES.replace(', ', '), (')}) t(x)",
    "signum of doubles": f"SELECT signum(x) FROM VALUES ({VALUES.replace(', ', '), (')}) t(x)",
    "zero's sign": "SELECT 1/sign(0.0D) , 1/sign(-0.0D)",
    "bigint": "SELECT sign(cast(5 as bigint)), sign(cast(0 as bigint)), sign(cast(-9223372036854775808 as bigint))",
}
for name, q in QUERIES.items():
    try:
        rows = [tuple(r) for r in spark.sql(q).collect()]
    except Exception as e:  # noqa: BLE001 - a probe records what it sees
        rows = f"{type(e).__name__}: {str(e).splitlines()[0]}"
    print(f"{name} | {rows}")
