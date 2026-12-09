### The docs say what a proved engine run covers

- [What a result rests on](trusted-base.md#what-a-proved-engine-run-covers) says what a proved run on an engine covers: the lowering of each expression, on a model of the engine's functions. The writer that prints the lowered plan, with its joins, windows, row numbering and inputs read more than once, is tested on every route. `route.evidence`, the `exact` class, the theorem cards and the docstrings of `Report.run` link to it ([#3100](https://github.com/AlexanderNenninger/substrait-lean/issues/3100)).
- Other corrected statements:
  - The default observation and a sink's default `reproducible=` treat list elements as a multiset and count `-0.0` and `0.0` as one zero and every NaN as one (`PLAN_BOUND`).
  - `sverify check` exits 0 for postconditions that are only checked on the data, unless you pass `--require-proved`.
  - `sverify-dbt` no longer says DuckDB raises on a `SUM` overflow: DuckDB returns a `HUGEINT` and doesn't raise.
  - `route="reference"` raises `ValueError`.
  - Neither `Report.run` nor `Report.to_sql` takes `deterministic=`.
