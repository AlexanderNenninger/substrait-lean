### A pinned engine option no longer reads as an open one

- Under `semantics="duckdb"`, a postcondition the portable semantics proves
  and DuckDB's own profile does not now says which options DuckDB sets to
  another value, which the proof does not cover yet (such as `agg_nulls`:
  DuckDB's `list` and `array_agg` keep NULLs), apart from those where DuckDB
  may compute other values (such as `sum_order`). sverify-dbt's reasons name
  them too
  ([#3175](https://github.com/AlexanderNenninger/substrait-lean/issues/3175)).
