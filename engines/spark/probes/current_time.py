"""Spark 4.3.0 (sverify's session settings): `current_timestamp()`, `now()` and
`current_date()` give one value per query, over many partitions and stages, in SQL and
in the DataFrame API; `current_date()` is the date in `spark.sql.session.timeZone`
(spark-current-timestamp-per-query, #1098 step 1, ruling 386 K4).

Run: `uv run --with 'pyspark==4.3.0' python engines/spark/probes/current_time.py`.
"""

import datetime as dt
import time

from pyspark.sql import SparkSession
from pyspark.sql import functions as F

# sverify_spark.dialect.SPARK_CONF's settings that bear on time values.
spark = (
    SparkSession.builder.master("local[4]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.sql.session.timeZone", "UTC")
    .config("spark.sql.timestampType", "TIMESTAMP_NTZ")
    .config("spark.sql.shuffle.partitions", "16")
    .config("spark.driver.memory", "2g")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
print("spark", spark.version)
print("adaptive", spark.conf.get("spark.sql.adaptive.enabled"))

# Wall time per row: `reflect` calls the JVM on every row, so it moves while the query runs.
WALL = "CAST(reflect('java.lang.System', 'currentTimeMillis') AS BIGINT)"
# 20 million rows in 64 partitions, with the wall time of each row (Spark refuses a
# nondeterministic argument of an aggregate, so it is projected first). The queries take
# them through a shuffle (GROUP BY) and a join: several stages.
ROWS = f"SELECT id, id % 1000 AS k, {WALL} AS w FROM range(0, 20000000, 1, 64)"


def show(name: str, q: str) -> None:
    t0 = time.monotonic()
    try:
        rows = [tuple(r) for r in spark.sql(q).collect()]
    except Exception as e:  # noqa: BLE001 - a probe records what it sees
        rows = f"{type(e).__name__}: {str(e).splitlines()[0]}"
    print(f"{name} | {rows} | {time.monotonic() - t0:.1f}s")


show(
    "typeof",
    "SELECT typeof(current_timestamp()), typeof(current_timestamp), typeof(now()),"
    " typeof(current_date()), typeof(current_date), typeof(curdate()), typeof(localtimestamp())",
)
show(
    "one value over 20M rows, 64 partitions, a shuffle",
    f"SELECT count(DISTINCT ts), count(DISTINCT n), count(DISTINCT d), count(*),"
    f" max(w) - min(w) AS wall_ms"
    f" FROM (SELECT k, max(current_timestamp()) AS ts, max(now()) AS n,"
    f" max(current_date()) AS d, max(w) AS w, count(*) AS c"
    f" FROM ({ROWS}) GROUP BY k)",
)
show(
    "per row, before any shuffle",
    f"SELECT count(DISTINCT current_timestamp()), count(DISTINCT now()),"
    f" count(DISTINCT current_date()), max(w) - min(w)"
    f" FROM ({ROWS}) WHERE id * id >= 0",
)
show(
    "now() = current_timestamp() in one row",
    "SELECT now() = current_timestamp(), current_timestamp = current_timestamp()",
)
show(
    "a scalar subquery, a CTE read twice, a join and a UNION ALL",
    f"WITH a AS (SELECT k, current_timestamp() AS ts FROM ({ROWS}) GROUP BY k),"
    f" b AS (SELECT k, now() AS ts, current_date() AS d FROM ({ROWS}) WHERE id % 7 = 0 GROUP BY k)"
    f" SELECT count(DISTINCT ts), count(DISTINCT d), min(same), count(*) FROM ("
    f" SELECT a.ts, b.d, a.ts = b.ts AND a.ts = (SELECT max(now()) FROM range(10)) AS same"
    f" FROM a JOIN b ON a.k = b.k"
    f" UNION ALL SELECT ts, current_date(), true FROM a)",
)
# Two statements: two values.
first = spark.sql("SELECT current_timestamp()").collect()[0][0]
time.sleep(0.2)
second = spark.sql("SELECT current_timestamp()").collect()[0][0]
print(f"two statements | {first} | {second} | differ: {first != second}")

# The DataFrame API: one optimizer run per action, so one value per action.
df = (
    spark.range(0, 20000000, 1, 64)
    .withColumn("k", F.col("id") % 1000)
    .withColumn("ts", F.current_timestamp())
    .withColumn("n", F.now())
    .withColumn("d", F.current_date())
    .withColumn("cd", F.curdate())
    .withColumn("w", F.expr(WALL))
)
agg = df.groupBy("k").agg(
    F.max("ts").alias("ts"),
    F.min("ts").alias("ts0"),
    F.max("n").alias("n"),
    F.max("d").alias("d"),
    F.max("cd").alias("cd"),
    F.max("w").alias("w1"),
    F.min("w").alias("w0"),
)
r = agg.agg(
    F.count_distinct("ts"),
    F.count_distinct("ts0"),
    F.count_distinct("n"),
    F.count_distinct("d"),
    F.count_distinct("cd"),
    F.max("w1") - F.min("w0"),
).collect()[0]
print(f"DataFrame, one action | {tuple(r)}")
both = agg.select(F.max("ts").alias("ts"), F.max("n").alias("n")).collect()[0]
print(f"DataFrame, now = current_timestamp | {both['ts'] == both['n']}")
one = df.select("ts").limit(1).collect()[0][0]
time.sleep(0.2)
two = df.select("ts").limit(1).collect()[0][0]
print(f"DataFrame, two actions on one DataFrame | {one} | {two} | differ: {one != two}")

# Adaptive execution off: the same, so the value does not come from AQE's replanning.
spark.conf.set("spark.sql.adaptive.enabled", "false")
show(
    "adaptive off: one value over a shuffle",
    f"SELECT count(DISTINCT ts), count(DISTINCT d), max(w) - min(w)"
    f" FROM (SELECT k, max(current_timestamp()) AS ts, max(current_date()) AS d,"
    f" max(w) AS w FROM ({ROWS}) GROUP BY k)",
)
spark.conf.set("spark.sql.adaptive.enabled", "true")

# The time zone: current_date() is the date of the instant in the session's zone;
# current_timestamp() is the instant whatever the zone.
for zone in ("UTC", "Pacific/Kiritimati", "Pacific/Pago_Pago"):
    spark.conf.set("spark.sql.session.timeZone", zone)
    row = spark.sql(
        "SELECT current_timezone(), current_date(), unix_micros(current_timestamp()),"
        " to_date(current_timestamp()), localtimestamp()"
    ).collect()[0]
    utc_date = dt.datetime.fromtimestamp(row[2] / 1e6, dt.UTC).date()
    print(
        f"timeZone {zone} | current_date {row[1]} | utc date {utc_date}"
        f" | current_date = to_date(current_timestamp()) {row[1] == row[3]}"
        f" | localtimestamp {row[4]}"
    )
    frame = spark.range(1).select(F.current_date(), F.current_timestamp()).collect()[0]
    print(f"timeZone {zone}, DataFrame | current_date {frame[0]} | {frame[1]!r}")
spark.conf.set("spark.sql.session.timeZone", "UTC")
spark.stop()
