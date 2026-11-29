"""MIN and MAX of arrays and structs on Spark 4.3.0 (ANSI): where a NULL element or
field sorts, against the reference's GREATEST at agg.order."""

from pyspark.sql import SparkSession

spark = (
    SparkSession.builder.master("local[1]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
print("spark", spark.version)
for name, q in [
    (
        "array, NULL element vs 2",
        "SELECT min(x), max(x) FROM VALUES (array(1, NULL)), (array(1, 2)) AS t(x)",
    ),
    (
        "array, NULL element vs 0",
        "SELECT min(x), max(x) FROM VALUES (array(1, NULL)), (array(1, 0)) AS t(x)",
    ),
    (
        "array grouped, NULL vs 2",
        "SELECT g, min(x), max(x) FROM VALUES (1, array(1, NULL)), (1, array(1, 2))"
        " AS t(g, x) GROUP BY g",
    ),
    (
        "struct, NULL field vs 2",
        "SELECT min(x), max(x) FROM VALUES (named_struct('a', 1, 'b', CAST(NULL AS INT))),"
        " (named_struct('a', 1, 'b', 2)) AS t(x)",
    ),
]:
    try:
        print(name, "|", [tuple(r) for r in spark.sql(q).collect()])
    except Exception as e:
        print(name, "|", type(e).__name__, str(e).splitlines()[0][:100])
spark.stop()
