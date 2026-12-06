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
D = "DECIMAL(28,2)"

QUERIES = [
    # A partial sum past 38 digits, the total within them.
    ("sum-partial-up-down", f"SELECT sum(x), typeof(sum(x)) FROM VALUES ({BIG}), ({BIG}), (-{BIG}) AS t(x)"),
    ("sum-partial-down-up", f"SELECT sum(x), typeof(sum(x)) FROM VALUES (-{BIG}), ({BIG}), ({BIG}) AS t(x)"),
    # The total past 38 digits.
    ("sum-total-over", f"SELECT sum(x) FROM VALUES ({BIG}), ({BIG}) AS t(x)"),
    # The result type and the exact total of `DECIMAL(18,2)` values.
    ("sum-18-2", "SELECT sum(x), typeof(sum(x)) FROM VALUES "
     "(CAST(9999999999999999.99 AS DECIMAL(18,2))), (CAST(9999999999999999.99 AS DECIMAL(18,2))), "
     "(CAST(-0.01 AS DECIMAL(18,2))), (CAST(NULL AS DECIMAL(18,2))) AS t(x)"),
    ("sum-none", "SELECT sum(x), typeof(sum(x)) FROM VALUES (CAST(NULL AS DECIMAL(18,2))) AS t(x)"),
    # Narrower precision at the same scale: the value, or out of range.
    ("cast-narrow-precision", f"SELECT x, CAST(x AS DECIMAL(18,2)), typeof(CAST(x AS DECIMAL(18,2))) FROM VALUES "
     f"(CAST(1234.56 AS {D})), (CAST(-1234.56 AS {D})), (CAST(9999999999999999.99 AS {D})), "
     f"(CAST(-9999999999999999.99 AS {D})), (CAST(NULL AS {D})) AS t(x)"),
    ("cast-narrow-over", f"SELECT CAST(x AS DECIMAL(18,2)) FROM VALUES (CAST(10000000000000000.00 AS {D})) AS t(x)"),
    ("cast-narrow-under", f"SELECT CAST(x AS DECIMAL(18,2)) FROM VALUES (CAST(-10000000000000000.00 AS {D})) AS t(x)"),
    # Wider scale: exact; and a wider scale that leaves too few integer digits.
    ("cast-widen-scale", "SELECT CAST(x AS DECIMAL(12,4)), CAST(x AS DECIMAL(38,10)) FROM VALUES "
     "(CAST(12345678.91 AS DECIMAL(10,2))), (CAST(-0.01 AS DECIMAL(10,2))) AS t(x)"),
    ("cast-widen-scale-over", "SELECT CAST(x AS DECIMAL(10,4)) FROM VALUES (CAST(12345678.91 AS DECIMAL(10,2))) AS t(x)"),
    # An integer to a decimal.
    ("cast-int", "SELECT CAST(x AS DECIMAL(18,2)), CAST(x AS DECIMAL(3,0)) FROM VALUES (CAST(123 AS BIGINT)), (CAST(-7 AS INT)) AS t(x)"),
    ("cast-int-over", "SELECT CAST(x AS DECIMAL(3,1)) FROM VALUES (CAST(123 AS BIGINT)) AS t(x)"),
    # Weaverstack's `Sales.OrderSummary` shape: the sum cast back to its argument's type.
    ("sum-cast-back", "SELECT k, CAST(sum(x) AS DECIMAL(18,2)) FROM VALUES "
     "('a', CAST(9999999999999999.99 AS DECIMAL(18,2))), ('a', CAST(-0.99 AS DECIMAL(18,2))), "
     "('b', CAST(9999999999999999.99 AS DECIMAL(18,2))), ('b', CAST(0.01 AS DECIMAL(18,2))) AS t(k, x) GROUP BY k ORDER BY k"),
]  # fmt: skip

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
    print("pyspark", pyspark.__version__, "java", spark.sparkContext._jvm.System.getProperty("java.version"),
          sys.platform)  # fmt: skip
    with tempfile.TemporaryDirectory() as d:
        # The partial-sum rows as a Parquet table of two partitions, in each order.
        for name, order in (("up-down", [1, 1, -1]), ("down-up", [-1, 1, 1])):
            vals = ", ".join(f"({'-' if s < 0 else ''}{BIG}, {i})" for i, s in enumerate(order))
            spark.sql(f"SELECT x, i FROM VALUES {vals} AS t(x, i)").repartition(1).sortWithinPartitions(
                "i").write.parquet(f"{d}/{name}")  # fmt: skip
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
