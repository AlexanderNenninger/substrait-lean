"""Ibis 12's PySpark backend on Spark 4.3.0: `ibis.now()` and `ibis.today()` compile to
`CURRENT_TIMESTAMP()` and `CURRENT_DATE`, so two reads in one query are one value,
over many partitions and a shuffle (spark-current-timestamp-per-query, #1098 step 1,
ruling 386 K4; Ibis's Polars backend folds each call into a literal of its own, IB-16).

Run: `uv run --with 'pyspark==4.3.0' --with 'ibis-framework[pyspark]==12.0.0' python
engines/spark/probes/current_time_ibis.py`.
"""

import time

import ibis
from pyspark.sql import SparkSession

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
print("spark", spark.version, "ibis", ibis.__version__)
WALL = "CAST(reflect('java.lang.System', 'currentTimeMillis') AS BIGINT)"
spark.sql(
    f"SELECT id, id % 1000 AS k, {WALL} AS w FROM range(0, 20000000, 1, 64)"
).createOrReplaceTempView("t")
con = ibis.pyspark.connect(spark)
t = con.table("t")

# Two reads of each in one query, per row and through a shuffle.
rows = t.mutate(a=ibis.now(), b=ibis.now(), d=ibis.today(), e=ibis.today())
print("compiled |", " ".join(ibis.to_sql(rows.select("a", "b", "d", "e")).split()))
per_row = rows.aggregate(
    na=rows.a.nunique(),
    nb=rows.b.nunique(),
    nd=rows.d.nunique(),
    same=(rows.a == rows.b).min(),
    same_d=(rows.d == rows.e).min(),
    wall_ms=rows.w.max() - rows.w.min(),
)
t0 = time.monotonic()
print("per row |", per_row.execute().to_dict("records"), f"| {time.monotonic() - t0:.1f}s")

grouped = rows.group_by("k").aggregate(a=rows.a.max(), b=rows.b.min(), d=rows.d.max())
joined = grouped.join(t.group_by("k").aggregate(m=t.id.max()).mutate(c=ibis.now()), "k")
shuffle = joined.aggregate(
    na=joined.a.nunique(),
    nc=joined.c.nunique(),
    same=((joined.a == joined.b) & (joined.a == joined.c)).min(),
)
t0 = time.monotonic()
print("shuffle and join |", shuffle.execute().to_dict("records"), f"| {time.monotonic() - t0:.1f}s")

# Two executions of one expression: two queries, two values.
one = t.limit(1).mutate(a=ibis.now()).execute()["a"][0]
time.sleep(0.2)
two = t.limit(1).mutate(a=ibis.now()).execute()["a"][0]
print(f"two executions | {one} | {two} | differ: {one != two}")
spark.stop()
