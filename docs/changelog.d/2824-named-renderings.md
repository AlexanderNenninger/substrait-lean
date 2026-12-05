### Named renderings, and a faster decimal-to-double cast on Spark

- The lowering coverage now labels as `rendered` each function of DuckDB,
  Spark and Polars that is written as a fixed composition of the engine's
  own, and [the trusted base](trusted-base.md#renderings) lists each with its
  fact and its test
  ([#2824](https://github.com/AlexanderNenninger/substrait-lean/issues/2824)).
- Spark SQL casts a decimal to a double with its own `CAST`, no longer
  through the decimal's text, which was about three times slower.
