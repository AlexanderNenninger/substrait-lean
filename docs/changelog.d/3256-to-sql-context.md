### `to_sql` writes `CURRENT_TIMESTAMP` and `CURRENT_DATE`

`Report.to_sql` writes a plan that reads `CURRENT_TIMESTAMP` or `CURRENT_DATE`
for DuckDB and Spark. A first CTE, `sverify_context`, binds `now` and `today`
to the engine's own functions at their native types, so the SQL gives the time
of its own run, one value per statement, as the query did before sverify read
it. The writer needs the engine's fact to say the functions give one value per
statement and are never NULL
([duckdb-current-timestamp-per-statement](../engines/duckdb/facts/duckdb-current-timestamp-per-statement.json),
[spark-current-timestamp-per-query](../engines/spark/facts/spark-current-timestamp-per-query.json)).
Another dialect, a plan whose context type is not the function's (Ibis's
`ibis.now()` is a `timestamp` without a zone) and a plan written as more than
one statement are refused, naming the reason. `Report.run` still binds the
context itself, once per run
([#3256](https://github.com/AlexanderNenninger/substrait-lean/issues/3256)).
