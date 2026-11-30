### A decimal CASE has its widest branch's digits

The checker typed a `CASE` (an Ibis `ifelse`, `cases` or `coalesce`) by its first branch. When the branches were decimals of one scale with other integer digits, a `SUM` or `+` of the `CASE` got a precision too small for the wider branch. It raised an overflow where Ibis on DuckDB gives the value. The `CASE` now has the widest branch's digits ([#2693](https://github.com/AlexanderNenninger/substrait-lean/issues/2693)).
