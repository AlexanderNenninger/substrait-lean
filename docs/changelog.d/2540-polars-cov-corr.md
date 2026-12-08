### Polars runs covariance and correlation

Polars runs `cov` and `corr` (SQL `covar_samp`, `covar_pop`, `corr`) of two
doubles, grouped or not, with its own `pl.cov` and `pl.corr`
([polars-cov](../engines/polars/facts/polars-cov.json),
[polars-corr-2](../engines/polars/facts/polars-corr-2.json)), within the bound
sverify proves for it and with the reference's NULL cases. A correlation of one
pair or of a side whose values are all equal is NULL, grouped and ungrouped: the
writer decides it from counts, `min` and `max`, where Polars's own value is NaN, 0
or a residue that depends on its threads
([polars-corr-degenerate-ungrouped](../engines/polars/facts/polars-corr-degenerate-ungrouped.json));
a side with an infinity raises, as on DuckDB and Spark. Before, the route
refused both on Polars as DuckDB and Spark only
([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)).
