### Polars: a decimal modulus of NULL by zero is NULL

On Polars, `d % n` of a decimal raised a division by zero on a row where `d` is NULL and `n` is 0, where the plan states NULL. It now gives NULL there, as DuckDB does, and still raises for a value over zero ([#2677](https://github.com/AlexanderNenninger/substrait-lean/issues/2677)).
