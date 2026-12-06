"""`sum` of a decimal and `CAST` between decimals in Spark (#866, #2977).

Does a decimal `sum` raise on a partial sum past its result type when the
total fits, and what does `CAST(x AS DECIMAL(p,s))` of a decimal give: exact
where the scale doesn't shrink, raising (ANSI) or NULL where the value doesn't
fit? Each query runs with ANSI on and off, on the folded path (a query over
`VALUES`) and the codegen path (`ConvertToLocalRelation` and `ConstantFolding`
excluded), and the sums also over a Parquet table of two partitions.
"""

import sys
import tempfile

import pyspark
from pyspark.sql import SparkSession

NINES = "9" * 37  # 37 digits: two of them make 38, three of them 39
BIG = f"CAST('{NINES}0' AS DECIMAL(38,0))"  # 9.99…e37, 38 digits
# Written negative: Spark's `-` rounds a decimal to 34 digits (SP-1, spark-decimal-negate).
NEG = f"CAST('-{NINES}0' AS DECIMAL(38,0))"
MAX = "9999999999999999.99"  # the largest DECIMAL(18,2)


def dec(v: str, t: str) -> str:
    return f"CAST({v} AS DECIMAL({t}))"


def rows(*xs: str, cols: str = "x") -> str:
    """An inline table of one row per value."""
    return "VALUES " + ", ".join(f"({x})" for x in xs) + f" AS t({cols})"


SUM = "SELECT sum(x), typeof(sum(x)) FROM "
TO_18_2 = "SELECT CAST(x AS DECIMAL(18,2)) FROM "
GROUPS = (("a", MAX), ("a", "-0.99"), ("b", MAX), ("b", "0.01"))
QUERIES = [
    # A partial sum past 38 digits, the total within them.
    ("sum-partial-up-down", SUM + rows(BIG, BIG, NEG)),
    ("sum-partial-down-up", SUM + rows(NEG, BIG, BIG)),
    # The total past 38 digits.
    ("sum-total-over", "SELECT sum(x) FROM " + rows(BIG, BIG)),
    # The result type and the exact total of `DECIMAL(18,2)` values.
    ("sum-18-2", SUM + rows(*(dec(v, "18,2") for v in (MAX, MAX, "-0.01", "NULL")))),
    ("sum-none", SUM + rows(dec("NULL", "18,2"))),
    # Narrower precision at the same scale: the value, or out of range.
    (
        "cast-narrow-precision",
        "SELECT x, CAST(x AS DECIMAL(18,2)), typeof(CAST(x AS DECIMAL(18,2))) FROM "
        + rows(*(dec(v, "28,2") for v in ("1234.56", "-1234.56", MAX, "-" + MAX, "NULL"))),
    ),
    ("cast-narrow-over", TO_18_2 + rows(dec("10000000000000000.00", "28,2"))),
    ("cast-narrow-under", TO_18_2 + rows(dec("-10000000000000000.00", "28,2"))),
    # Wider scale: exact; and a wider scale that leaves too few integer digits.
    (
        "cast-widen-scale",
        "SELECT CAST(x AS DECIMAL(12,4)), CAST(x AS DECIMAL(38,10)) FROM "
        + rows(dec("12345678.91", "10,2"), dec("-0.01", "10,2")),
    ),
    (
        "cast-widen-scale-over",
        "SELECT CAST(x AS DECIMAL(10,4)) FROM " + rows(dec("12345678.91", "10,2")),
    ),
    # An integer to a decimal.
    (
        "cast-int",
        "SELECT CAST(x AS DECIMAL(18,2)), CAST(x AS DECIMAL(3,0)) FROM "
        + rows("CAST(123 AS BIGINT)", "CAST(-7 AS INT)"),
    ),
    ("cast-int-over", "SELECT CAST(x AS DECIMAL(3,1)) FROM " + rows("CAST(123 AS BIGINT)")),
    # Weaverstack's `Sales.OrderSummary` shape: the sum cast back to its argument's type.
    (
        "sum-cast-back",
        "SELECT k, CAST(sum(x) AS DECIMAL(18,2)) FROM "
        + rows(*(f"'{k}', {dec(v, '18,2')}" for k, v in GROUPS), cols="k, x")
        + " GROUP BY k ORDER BY k",
    ),
]

BASE = {
    "spark.ui.enabled": "false",
    "spark.sql.shuffle.partitions": "2",
    "spark.sql.session.timeZone": "UTC",
}
CODEGEN = (
    "org.apache.spark.sql.catalyst.optimizer.ConvertToLocalRelation,"
    "org.apache.spark.sql.catalyst.optimizer.ConstantFolding"
)


def show(spark: SparkSession, sql: str) -> str:
    try:
        rows = spark.sql(sql).collect()
    except Exception as e:  # noqa: BLE001 - Spark raises a variety
        return "error " + str(e).splitlines()[0][:220]
    return "; ".join("(" + ", ".join(str(v) for v in r) + ")" for r in rows)


def main() -> None:
    builder = SparkSession.builder.master("local[2]")
    for k, v in BASE.items():
        builder = builder.config(k, v)
    spark = builder.getOrCreate()
    spark.sparkContext.setLogLevel("OFF")
    java = spark.sparkContext._jvm.System.getProperty("java.version")
    print("pyspark", pyspark.__version__, "java", java, sys.platform)
    with tempfile.TemporaryDirectory() as d:
        # The partial-sum rows as a Parquet table of two partitions, in each order.
        for name, order in (("up-down", [1, 1, -1]), ("down-up", [-1, 1, 1])):
            ordered = (f"{NEG if s < 0 else BIG}, {i}" for i, s in enumerate(order))
            vals = rows(*ordered, cols="x, i")
            table = spark.sql(f"SELECT x, i FROM {vals}").repartition(1)
            table.sortWithinPartitions("i").write.parquet(f"{d}/{name}")
        for ansi in ("true", "false"):
            spark.conf.set("spark.sql.ansi.enabled", ansi)
            for path, rules in (("folded", ""), ("codegen", CODEGEN)):
                spark.conf.set("spark.sql.optimizer.excludedRules", rules)
                for name, sql in QUERIES:
                    print(f"ansi={ansi} {path} {name}: {show(spark, sql)}")
            spark.conf.set("spark.sql.optimizer.excludedRules", "")
            for name in ("up-down", "down-up"):
                spark.read.parquet(f"{d}/{name}").createOrReplaceTempView("p")
                print(f"ansi={ansi} parquet sum-partial-{name}: "
                      f"{show(spark, 'SELECT sum(x), typeof(sum(x)) FROM p')}")  # fmt: skip
                two = spark.read.parquet(f"{d}/{name}").repartition(2)
                two.createOrReplaceTempView("p2")
                print(f"ansi={ansi} parquet-2 sum-partial-{name}: "
                      f"{show(spark, 'SELECT sum(x) FROM p2')}")  # fmt: skip
    spark.stop()


if __name__ == "__main__":
    main()
