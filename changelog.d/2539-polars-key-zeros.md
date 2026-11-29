### Polars's keys hold the two zeros as one (#2539)

Polars's profile now states that `-0.0` and `0.0` are one key at joins, `group_by`, `unique` and window partitions, as probed on Polars 2.1.0 in memory and streaming (`polars-join-float-keys`). A plan whose doubles reach those keys, such as a count of distinct rows, is now proved exact on Polars where it was observed up to one zero before, and a rerun of it no longer needs `equivalent(zeros="canon")`. The facts `duckdb-float-keys` and `spark-float-keys` record the same for DuckDB and Spark.
