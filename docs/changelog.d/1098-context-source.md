### `CURRENT_TIMESTAMP` and `CURRENT_DATE` verify as inputs

Sverify reads `CURRENT_TIMESTAMP` and `now()`, `CURRENT_DATE` and `today()` in
DuckDB's SQL, and `ibis.now()` and `ibis.today()` under DuckDB's or the portable
semantics on DuckDB or unbound tables, as the columns `now` and
`today` of a one-row input, `sverify_context`
([the context source](decisions.md#d80-environment-values-are-inputs-the-context-source)).
Every proof holds for every value of them, and a key or a row count of the plan
keeps its proof through them. `Report.run` binds them once per run and the
report's notes show the binding. An incremental view in SQL that reads them is
recomputed on every refresh, and says why
([#742](https://github.com/AlexanderNenninger/substrait-lean/issues/742)).
DuckDB gives them one value per statement, the transaction's start
([duckdb-current-timestamp-per-statement](../engines/duckdb/facts/duckdb-current-timestamp-per-statement.json)).
A contract cannot name the context yet, `to_sql` does not write it yet, and
other dialects, a precision (`CURRENT_TIMESTAMP(3)`), `random()` and `uuid()`
stay refused ([#1098](https://github.com/AlexanderNenninger/substrait-lean/issues/1098)).
