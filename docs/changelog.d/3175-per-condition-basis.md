### An option without a basis unproves only the conditions it reaches

Under `semantics="duckdb"`, an option where DuckDB's profile differs from the
reference without a basis no longer unproves every postcondition and key of
the plan. It unproves those that read a column it can move, and every one
where it can choose the rows (through a filter, a join, a group key, an
`UNNEST`, a `DISTINCT` or a top-N). The others keep their proof. A list
aggregate (`array_agg`, `list`), whose NULLs DuckDB keeps, now leaves a
postcondition on the group column proved. An unproved condition's
`profile_open` and its reason name only the options that reach it.
sverify-dbt's sample project now proves the primary key of
`customer_revenue_by_category`, and `check` exits 0 on it. ([#3175](https://github.com/AlexanderNenninger/substrait-lean/issues/3175))
