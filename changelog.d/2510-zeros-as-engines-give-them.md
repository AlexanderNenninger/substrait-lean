### A zero result is the engine's own member of the class

Sverify promises a double's zero up to its sign, and an engine may give either `0.0` or `-0.0` (ruling 301). Runs no longer rewrite the zeros an engine gives:

- On Polars, a sum, difference, power, `MIN`, `MAX`, `SUM` or `AVG` of doubles, and a group's key, come as Polars gives them. Before, a written shim gave IEEE's sign or `0.0`.
- On DuckDB and Spark, `MIN`, `MAX`, `QUANTILE_DISC` and keys of doubles come as the engine gives them. DuckDB's `QUANTILE_CONT` still prints `0.0`.

The results are the same up to the zero's sign, and Polars's arithmetic runs faster. A rerun compared under `sv.equivalent(zeros="exact")` is now refused where the engine's zero may change from run to run. To fix the sign, write it in the plan, for example `CASE WHEN x = 0 THEN 0.0 ELSE x END` ([#2510](https://github.com/AlexanderNenninger/substrait-lean/issues/2510)).
