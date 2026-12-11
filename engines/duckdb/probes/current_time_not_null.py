"""DuckDB 2.0.1: `CURRENT_TIMESTAMP`, `now()`, `CURRENT_DATE` and `today()` are never NULL, in
a plain select, over many rows, over many rows and in a subquery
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
}
for name, q in QUERIES.items():
    print(f"{name} | {con.sql(q).fetchall()}")
