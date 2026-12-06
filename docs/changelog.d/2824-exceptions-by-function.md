### A plan that calls `QUANTILE_DISC` or `MODE` says its verdict rests on the writer

The Polars and Spark writers compose `QUANTILE_DISC` (both) and Polars's `MODE` from
a sort and a rank, outside every proof. A report on a plan that calls one now says so
in the engine's `shims`, and the plan's evidence on that engine is `tested`
([the trusted base](../trusted-base.md),
[#2824](https://github.com/AlexanderNenninger/substrait-lean/issues/2824)). No verdict changes.
