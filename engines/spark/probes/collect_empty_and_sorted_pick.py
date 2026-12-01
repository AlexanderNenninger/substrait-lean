"""Spark 4.3.0 (ANSI): `collect_list` and `array_agg` of no values, and the ordered pick the
writer builds from `array_sort` (#2824 S5, S6)."""

from pyspark.sql import SparkSession

spark = (
    SparkSession.builder.master("local[2]")
    .config("spark.sql.ansi.enabled", "true")
    .config("spark.ui.enabled", "false")
    .getOrCreate()
)
spark.sparkContext.setLogLevel("ERROR")
print("spark", spark.version)
NULLS = "VALUES (1, CAST(NULL AS INT)), (1, CAST(NULL AS INT)), (2, 5) AS t(g, x)"
NONE = "FROM VALUES (1) AS t(x) WHERE x > 1"
cases = [
    # S5: no values.
    ("collect_list, no rows", f"SELECT collect_list(x) {NONE}"),
    ("array_agg, no rows", f"SELECT array_agg(x) {NONE}"),
    ("collect_list, NULLs only", f"SELECT collect_list(x) FROM {NULLS} WHERE g = 1"),
    ("array_agg, NULLs only", f"SELECT array_agg(x) FROM {NULLS} WHERE g = 1"),
    (
        "collect_list grouped",
        f"SELECT g, collect_list(x), array_agg(x) FROM {NULLS} GROUP BY g ORDER BY g",
    ),
    (
        "collect_list FILTER false",
        "SELECT collect_list(x) FILTER (WHERE x > 9) FROM VALUES (1), (2) AS t(x)",
    ),
    (
        "collect_list, empty is NULL?",
        f"SELECT collect_list(x) IS NULL, size(collect_list(x)) {NONE}",
    ),
    ("string_agg, no rows", "SELECT string_agg(s, ',') FROM VALUES ('a') AS t(s) WHERE s = 'b'"),
    (
        "collect_list window, NULL frame",
        f"SELECT g, collect_list(x) OVER (PARTITION BY g) FROM {NULLS} ORDER BY g",
    ),
    # S6: the ends of a sorted list, and of an empty one.
    (
        "element 1 and -1 of []",
        "SELECT try_element_at(array(), 1), try_element_at(CAST(array() AS ARRAY<INT>), -1)",
    ),
]
# Sorted by the key alone equals sorted by the key, then the input position: a stable sort.
STABLE = (
    "SELECT array_sort(a, (l, r) -> CASE WHEN l.k < r.k THEN -1 WHEN l.k > r.k THEN 1 ELSE 0 END)"
    " = array_sort(a, (l, r) -> CASE WHEN l.k < r.k THEN -1 WHEN l.k > r.k THEN 1"
    " WHEN l.v < r.v THEN -1 WHEN l.v > r.v THEN 1 ELSE 0 END)"
    " FROM (SELECT transform(sequence(0, {n} - 1),"
    " i -> named_struct('k', (i * 7919) % {m}, 'v', i)) AS a)"
)
for n in (2, 31, 32, 33, 64, 1000, 100000):
    for m in (1, 3, 1000):
        name = f"array_sort keeps ties in input order, n={n} keys={m}"
        cases.append((name, STABLE.format(n=n, m=m)))
for name, q in cases:
    try:
        print(name, "|", [tuple(r) for r in spark.sql(q).collect()])
    except Exception as e:
        print(name, "|", type(e).__name__, str(e).splitlines()[0][:120])
spark.stop()
