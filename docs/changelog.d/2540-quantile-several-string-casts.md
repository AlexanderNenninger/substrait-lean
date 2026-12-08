### Polars and Spark run a quantile of several fractions

`quantile([q1, q2, …])` runs on Polars and Spark, grouped or not, with an empty group
giving NULL. Each writer reads the list the plan builds from the quantiles (a chain of
`list_prepend` ending in `[]`) and writes the engine's own list constructor
(`pl.concat_list`, `array`), which keeps NULL elements, their order and their type
([polars-list-constructor](../engines/polars/facts/polars-list-constructor.json),
[spark-list-constructor](../engines/spark/facts/spark-list-constructor.json)). A
`list_prepend` of any other shape stays refused there.

A cast of a string column, `CAST` and `TRY_CAST` alike, is refused on Polars and Spark by
design: it is DuckDB's parsing rules ([#806](https://github.com/AlexanderNenninger/substrait-lean/issues/806)),
which neither engine shares. The refusal names the cast and says it runs on DuckDB; a
cast of a constant string is folded and runs everywhere.
