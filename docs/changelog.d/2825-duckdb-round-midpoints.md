### `round(x, d)` on DuckDB 2.0.1 gives the reference's value at a midpoint

At 1 to 22 digits, DuckDB 2.0.1's own `round(x, d)` lets the exact product decide a
midpoint: `round(2.675, 2)` is `2.67` there, where the reference gives `2.68`
([duckdb-round-digits-3](../engines/duckdb/facts/duckdb-round-digits-3.json),
[#2825](https://github.com/AlexanderNenninger/substrait-lean/issues/2825)). Sverify's
DuckDB SQL now writes `round(x * 10^d) / 10^d` at those digits, as its Spark SQL does,
so a verified plan gives the reference's value on DuckDB 2.0.0 and 2.0.1 alike.
`verify(..., semantics="duckdb")` refuses `round(x, d)` of a double at those digits,
since the DuckDB profile states 2.0.0's value there; verify under the default semantics to run it.
