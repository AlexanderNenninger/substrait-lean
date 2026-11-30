### Rounding runs as the engines' own `ROUND` and `CEIL`

`round`, `round_even`, `ceil` and `round(x, d)` of a double now give IEEE's `-0.0` for a negative
value that rounds to zero in the model, as DuckDB and Polars do
([D75](docs/decisions.md#d75-the-reference-keeps-ieees-zero-under-rounding),
[#2796](https://github.com/AlexanderNenninger/substrait-lean/issues/2796)). The SQL sverify writes
for DuckDB and the Polars run call the engines' own functions, with no `CASE` around them. Results
change only in a zero's sign, which `round_zero_sign` leaves open: stored sinks are not
recomputed.
