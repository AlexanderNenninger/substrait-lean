### `round(x, d)` gives `0.0` where a negative value rounds to zero

The reference's `round(x, d)` now keeps a zero as it is and gives `0.0` where a
negative value rounds to zero (`round(-0.004, 2)`), as `round(x)` already did.
Before, it gave IEEE's `-0.0`. Both zeros are one class under the default lens,
so this changes results only under `zeros="exact"`. On DuckDB and Polars,
`round(x, d)` now comes from a template the Lean build proves gives the
reference's value, `0.0` included. DuckDB's SQL for it is shorter, at some cost
in speed (#2586).
