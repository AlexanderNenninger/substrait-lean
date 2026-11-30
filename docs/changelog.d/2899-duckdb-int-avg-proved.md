### DuckDB's integer `AVG` is proved

An `AVG` declared to give an integer is written on DuckDB as the exact sum truncated by the count, `CAST(SUM(v) // COUNT(v) AS BIGINT)` over a HUGEINT sum, as before. The report now lists that rendering as proved, by `Shim.avg_trunc` on the fact [`duckdb-avg-int-rendering`](../engines/duckdb/facts/duckdb-avg-int-rendering.json). A differential test checks it at every integer width, past 2⁶³ ([#2824](https://github.com/AlexanderNenninger/substrait-lean/issues/2824)).
