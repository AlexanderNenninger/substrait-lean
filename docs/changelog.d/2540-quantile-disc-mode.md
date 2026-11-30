### Polars and Spark run the discrete quantile and mode

Polars and Spark run `quantile_disc`, so also the `median` and `quantile` of strings and dates, and `mode`, of a column or an expression ([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)). The quantile takes the value at ⌈n·q⌉ of the sorted values, exactly for integers past 2^53 too. `mode` gives the smallest of the most frequent values. A `mode` sorted by anything other than its own value is refused. The continuous quantile and the `median` of numbers stay DuckDB's until a guard covers infinite neighbours.
