### The core imports no engine package

`sverify` no longer imports `sverify_duckdb`
([#3396](https://github.com/AlexanderNenninger/sverify/issues/3396)). A SQL
string's lift, and the context it reads, go through the installed front-end
of its dialect, `sverify.profiles.SQL_DIALECT` (DuckDB's). `Runtime` gains
four methods with defaults:
- `read`: a table format's files as Arrow rows. `Scan.to_arrow` calls it on
  the default engine's runtime.
- `ibis`: the Ibis backend of a connection's tables.
- `sink_writer`: the engine's writer of a Delta or Iceberg sink's Parquet
  files.
- `limits`: what the engine makes of `SVERIFY_MEMORY_LIMIT`.

Whether an engine reaches a Delta table's files in S3 is now its runtime's
`reads`. `Scan.attach` is gone, and DuckDB's
`sverify_duckdb.scan.attach_scan` views a scan. The core's sink writer
moved to `sverify_duckdb.sink`. `PLUGIN_API` stays 9: the new methods have
defaults.
