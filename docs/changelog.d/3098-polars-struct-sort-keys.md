### Polars refuses sorts on struct keys

- A Polars run of a plan that sorts by a struct column, in an `ORDER BY`, a
  window's order or an ordered `first`, `last` or `array_agg`, could keep
  other rows than the reference where a struct field is NULL: Polars sorts
  the NULL field first, the reference last. The verdict said proved. Polars
  now refuses such a sort, as it already refused list keys; run the plan on
  DuckDB
  ([#3098](https://github.com/AlexanderNenninger/substrait-lean/issues/3098)).
