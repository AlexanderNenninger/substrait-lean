### Continuous quantiles on Polars and Spark are reported as tested

`median()` and `quantile(q)` on Polars and Spark take the two neighbouring
values in sverify's translation, which no proof covers. The report now says so:
the `quantile_guard` rows count as tested, not proved, and
[the trusted base](../trusted-base.md) states what is trusted
([#2824](https://github.com/AlexanderNenninger/substrait-lean/issues/2824)). No
verdict changes.
