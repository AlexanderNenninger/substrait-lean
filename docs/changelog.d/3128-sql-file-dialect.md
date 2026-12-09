### `sverify check FILE.sql` reads the file's dialect throughout

`--schema` reads each type as the file's dialect names it, so in DuckDB's SQL
`INT8` is BIGINT, `INT` is INTEGER and `FLOAT` is REAL, where it used to read
Ibis's `int8`, `int64` and `float64` and prove a query under the wrong widths
([#3128](https://github.com/AlexanderNenninger/substrait-lean/issues/3128)). A
type the dialect does not name, such as Ibis's `!int64`, is a usage error.
`--dialect spark` verifies the query as Spark's SQL, through Spark's lift,
where it used to verify the text as DuckDB's
([#3129](https://github.com/AlexanderNenninger/substrait-lean/issues/3129)).
