### A continuous quantile of `-inf` and NaN is NaN on Spark and Polars

`median()` and `quantile(q)` of a group whose neighbours of `(n − 1)·q` are `-inf` and NaN now give NaN on Spark and Polars, as on DuckDB. They gave `-inf`, which the reference also allows, so no verdict changes ([#2983](https://github.com/AlexanderNenninger/substrait-lean/issues/2983)).
