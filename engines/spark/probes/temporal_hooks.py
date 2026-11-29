"""#2824 S8: Spark 4.3.0's temporal hooks against the plain builtin each replaces,
on edge inputs. Where the two agree on every input, the hook changes nothing."""

from pyspark.sql import SparkSession

spark = (
    SparkSession.builder.master("local[1]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.sql.session.timeZone", "UTC")
    .config("spark.sql.timeType.enabled", "true")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
TS = [
    "2024-01-01 00:00:00",
    "2024-02-29 23:59:59.999999",
    "2023-12-31 12:34:56.5",
    "1970-01-01 00:00:00.000001",
    "2021-01-03 05:06:07.123456",
    "2021-01-04 00:00:00",
    "0001-01-01 00:00:00",
    "9999-12-31 23:59:59.999999",
]


def ts(s):
    return f"TIMESTAMP_NTZ '{s}'"


def cmp(name, hook, plain, inputs):
    bad = []
    for x in inputs:
        try:
            a = spark.sql(f"SELECT {hook(x)}").collect()[0][0]
        except Exception as e:
            a = f"ERR {type(e).__name__}"
        try:
            b = spark.sql(f"SELECT {plain(x)}").collect()[0][0]
        except Exception as e:
            b = f"ERR {type(e).__name__}"
        if a != b:
            bad.append((x, a, b))
    print(f"{name}: {'same on all' if not bad else f'differs on {len(bad)}: ' + repr(bad[:2])}")


def sec(x):
    return f"extract(SECOND FROM {ts(x)})"


cmp(
    "date_part second (FLOOR vs second())",
    lambda x: f"CAST(CAST(FLOOR({sec(x)}) AS BIGINT) AS INT)",
    lambda x: f"second({ts(x)})",
    TS,
)
cmp(
    "date_part second (FLOOR vs CAST)",
    lambda x: f"CAST(CAST(FLOOR({sec(x)}) AS BIGINT) AS INT)",
    lambda x: f"CAST({sec(x)} AS INT)",
    TS,
)
cmp(
    "date_part millisecond (FLOOR vs CAST)",
    lambda x: f"CAST(CAST(FLOOR({sec(x)} * 1000) AS BIGINT) AS INT)",
    lambda x: f"CAST({sec(x)} * 1000 AS INT)",
    TS,
)
cmp(
    "date_part dow (dayofweek - 1 vs extract DOW)",
    lambda x: f"dayofweek({ts(x)}) - 1",
    lambda x: f"extract(DOW FROM {ts(x)})",
    TS,
)
cmp(
    "date_part dow (dayofweek - 1 vs weekday)",
    lambda x: f"dayofweek({ts(x)}) - 1",
    lambda x: f"weekday({ts(x)})",
    TS,
)
cmp(
    "date_part week (extract WEEK vs weekofyear)",
    lambda x: f"extract(WEEK FROM {ts(x)})",
    lambda x: f"weekofyear({ts(x)})",
    TS,
)
cmp(
    "date_trunc day (NTZ cast vs date_trunc)",
    lambda x: f"CAST(CAST({ts(x)} AS DATE) AS TIMESTAMP_NTZ)",
    lambda x: f"date_trunc('DAY', {ts(x)})",
    TS,
)
cmp(
    "date_trunc month (trunc NTZ vs date_trunc)",
    lambda x: f"CAST(trunc(CAST({ts(x)} AS DATE), 'MONTH') AS TIMESTAMP_NTZ)",
    lambda x: f"date_trunc('MONTH', {ts(x)})",
    TS,
)
cmp(
    "add_months timestamp (ym interval vs add_months)",
    lambda x: f"{ts(x)} + make_ym_interval(0, 1)",
    lambda x: f"add_months({ts(x)}, 1)",
    TS,
)
TOD = ["TIME '00:00:00'", "TIME '23:59:59.999999'", "TIME '12:00:00.5'"]
cmp(
    "time_add (wrap vs + INTERVAL)",
    lambda t: (
        f"time_from_micros((time_diff('MICROSECOND', TIME '00:00:00', {t}) + 3600000000)"
        " % 86400000000)"
    ),
    lambda t: f"{t} + INTERVAL '1' HOUR",
    TOD,
)
cmp(
    "time_part second (micros vs second())",
    lambda t: f"((time_diff('MICROSECOND', TIME '00:00:00', {t}) div 1000000) % 60)",
    lambda t: f"second({t})",
    TOD,
)
spark.stop()
