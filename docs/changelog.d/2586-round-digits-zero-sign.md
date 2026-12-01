### `round(x, d)` gives `0.0` where a negative value rounds to zero

The reference's `round(x, d)` now keeps a zero as it is and gives `0.0` where a
negative value rounds to zero (`round(-0.004, 2)`), as `round(x)` already did.
Before, it gave IEEE's `-0.0`. Both zeros are one class under the default lens,
so this changes results only under `zeros="exact"`. On Polars, and on DuckDB
where `d` is 0 or less or more than 22, `round(x, d)` now comes from a template
the Lean build proves gives the reference's value, `0.0` included; DuckDB's SQL
for it there is shorter, at some cost in speed. At 1 to 22 digits DuckDB runs
`round(x * 10^d) / 10^d` ([#2825](https://github.com/AlexanderNenninger/substrait-lean/issues/2825), [#2586](https://github.com/AlexanderNenninger/substrait-lean/issues/2586)).
