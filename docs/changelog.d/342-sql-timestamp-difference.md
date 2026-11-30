### DuckDB SQL: TIMESTAMP - TIMESTAMP verifies

The SQL lift reads `TIMESTAMP - TIMESTAMP` as an interval, as the Ibis producer reads a
timestamp delta, so sessionization's `ts - lag(ts) OVER (...) > INTERVAL 30 MINUTE` verifies,
and so does a timestamp plus or minus such a difference
([#342](https://github.com/AlexanderNenninger/substrait-lean/issues/342)). An INTERVAL output
column is still refused.
