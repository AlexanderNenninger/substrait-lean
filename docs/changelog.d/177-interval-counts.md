### Counts of intervals and `epoch_ms` in DuckDB's SQL

- `n * INTERVAL 1 DAY` and `INTERVAL (n) DAY` with an integer column `n`
  (dbt's `dateadd` on DuckDB), added to a DATE or a TIMESTAMP. A count of
  months still needs a constant.
- `epoch_ms(n)`, the TIMESTAMP `n` milliseconds after 1970-01-01.
- A DATE plus an interval computed from timestamps (`day + (ts - ts)`), a
  TIMESTAMP as in DuckDB.
