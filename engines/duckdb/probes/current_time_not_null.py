"""DuckDB 2.0.1: `CURRENT_TIMESTAMP`, `now()`, `CURRENT_DATE` and `today()` are never NULL, in
a plain select, over many rows, in a subquery and on the empty side of a left join
(duckdb-current-timestamp-per-statement, #3256, ruling 395 W5).

Run: `uv run --with 'duckdb==2.0.1' python engines/duckdb/probes/current_time_not_null.py`.
"""

# ruff: noqa: E501
import duckdb

con = duckdb.connect()
print("duckdb", duckdb.__version__)
QUERIES = {
    "plain": "SELECT now() IS NULL, current_timestamp IS NULL, current_date IS NULL, today() IS NULL",
    "types": "SELECT typeof(current_timestamp), typeof(current_date)",
    "30M rows": "SELECT count(*) FROM range(30000000) t(i) WHERE now() IS NULL OR current_date IS NULL",
    "subquery": "SELECT (SELECT now() IS NULL), (SELECT current_date IS NULL FROM range(3) LIMIT 1)",
    "empty join": "SELECT count(*) FROM (SELECT 1 AS k) a LEFT JOIN (SELECT 2 AS k, now() AS n FROM range(1)) b ON a.k = b.k WHERE b.n IS NULL",
}
for name, q in QUERIES.items():
    print(f"{name} | {con.sql(q).fetchall()}")
