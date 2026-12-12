### An engine's refusals in its own package

What only DuckDB refuses now lives in `sverify-duckdb`
([#3396](https://github.com/AlexanderNenninger/sverify/issues/3396)).
`Profile.refuse` is called on each plan verified under a profile, whatever
its frontend; DuckDB's refuses `round(x, d)` of a double at the digits where
DuckDB 2.0.1 decides a midpoint otherwise. `Dialect.refuse_plan` is the
writer's limit, which the route check reports before anything runs; DuckDB's
refuses a `DECIMAL(38, 38)` cast to a string. In `sverify.sql.lowering`,
`render` and `table` name their engine's table, with no DuckDB default.
