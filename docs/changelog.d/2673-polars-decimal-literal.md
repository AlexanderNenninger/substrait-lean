### Polars: a decimal constant of more than 28 digits keeps every digit

On Polars, a plan's decimal literal with more than 28 significant digits ran with a rounded value, and one of 38 digits could come out NULL, where the plan and DuckDB keep it exact. The same path reads an input inlined into the plan. Polars now reads the literal exactly ([#2673](https://github.com/AlexanderNenninger/substrait-lean/issues/2673)).
