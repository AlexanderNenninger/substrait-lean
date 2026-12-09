### Changed

- `verify(sql, tables=...)` reads type names as DuckDB names them, because the query is DuckDB's SQL. This is a breaking change for SQL schemas:
  - `int8` (or `INT8`) is now BIGINT, not an 8-bit integer; write `TINYINT` for 8 bits;
  - `float` (or `FLOAT`) is now the 4-byte REAL, not float64; write `DOUBLE` or `float64` for 64 bits;
  - `int` is now INTEGER, 32 bits, not int64; write `BIGINT` for 64 bits;
  - `decimal` is now `DECIMAL(18,3)`, DuckDB's default, not an unparameterized decimal; write the precision and scale;
  - `interval` is now an interval in microseconds, not seconds.

  A `NOT NULL` suffix or Ibis's `!` prefix still works, and a name DuckDB does not know is still read as Ibis's (`float64`, `!string`). Before, Ibis's reading came first, so a proof could miss an overflow DuckDB raises.
- The `tables` of an Ibis expression keep Ibis's names, unchanged.
- sverify-dbt passes DuckDB's `DESCRIBE` types, so its `FLOAT` columns are now REAL, as DuckDB stores them (#3144).
