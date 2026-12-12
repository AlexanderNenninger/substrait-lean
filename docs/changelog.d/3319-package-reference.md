### API reference for `sverify-dbt` and the engine packages

The docs site has a "Packages" section: the reference of `sverify-dbt`, `sverify-duckdb`, `sverify-polars` and `sverify-spark`, built from their docstrings. `sverify-duckdb`, `sverify-polars` and `sverify-spark` now declare an `__all__` (`PLUGIN`, `SETTINGS`, and the dialect constants `DUCKDB`, `SPARK` and `SPARK_CONF` in their `dialect` modules), and a test fails where a public name of a package has no docstring or no entry ([#3319](https://github.com/AlexanderNenninger/sverify/issues/3319)).
