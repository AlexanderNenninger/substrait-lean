### A typed NULL keeps its type above two projections

`CAST(NULL AS DOUBLE)` projected beside a sum of two nested calls, such as
`(- d) + (d + d)`, was still written as an `i64` NULL, so Polars returned an
`int64` column and DuckDB an untyped one. The written plan now keeps the
declared type there too
([#2764](https://github.com/AlexanderNenninger/substrait-lean/issues/2764)).
