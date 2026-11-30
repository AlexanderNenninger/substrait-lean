### Argmin and argmax route to Polars and Spark

A verified `argmin` or `argmax` now runs on Polars and Spark, as an ordered `first` ([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)). Before, the route refused it as DuckDB-only, though both engines ran the plan.
