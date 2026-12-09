### DuckDB's profile states its decimal rounding

Under `semantics="duckdb"`, a decimal's result and a cast to a smaller scale or
from a double round half away from zero, as
[duckdb-decimal-arith](../engines/duckdb/facts/duckdb-decimal-arith.json) finds
DuckDB does. The profile left that rounding open before, so a plan with decimal
arithmetic, TPC-H's among them, was not proved under DuckDB's own semantics. The
profile also states three more choices its facts pin at the reference's:
`substring`'s range
([duckdb-substring-range](../engines/duckdb/facts/duckdb-substring-range.json)),
`variance`'s distribution
([duckdb-var-distribution](../engines/duckdb/facts/duckdb-var-distribution.json))
and `ntile`'s buckets ([duckdb-ntile](../engines/duckdb/facts/duckdb-ntile.json))
([#2545](https://github.com/AlexanderNenninger/substrait-lean/issues/2545)).
