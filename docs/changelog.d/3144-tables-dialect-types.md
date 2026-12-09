### Fixed

- `verify(sql, tables=...)` reads a type name as DuckDB names it: `INT8` is BIGINT and `FLOAT` is the 4-byte REAL, with a `NOT NULL` suffix or Ibis's `!` prefix. A name DuckDB does not name is Ibis's (`float64`, `!string`). Before, Ibis's reading came first, so `INT8` was 8-bit and `FLOAT` 64-bit, and a proof could miss a DuckDB overflow. sverify-dbt passes DuckDB's `DESCRIBE` types, so its `FLOAT` columns are now REAL. An Ibis expression's `tables` keep Ibis's names (#3144).
