### The operations that group rows are the engine's

A `Runtime` that keeps an incremental pipeline's state now implements the
operations that group rows or match whole rows
([#3396](https://github.com/AlexanderNenninger/sverify/issues/3396)):
`consolidated`, `matching`, `split_matching`, `missing`, `weights_in`,
`duplicate_keys`, `duplicate_key_rows`, `key_counts` and `key_indices`, and
`row_count` for the engine's own handles. They're abstract in `sverify`,
which no longer writes DuckDB SQL for them. `sverify_duckdb.weighted.WeightedSQL`
implements them with DuckDB's SQL, unchanged. Polars's and Spark's stores use
it, and their `run` extras bring `sverify-duckdb[run]`. A runtime that only
runs plans leaves them abstract, and a refresh on its engine is refused by name.
Expanding a weighted table into its rows runs in pyarrow. `PLUGIN_API` is 9:
engine packages need the same release.
