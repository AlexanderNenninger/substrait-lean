### A decimal quotient runs on DuckDB at every scale it verifies, and a wide divisor is refused

A decimal divided by an integer (`sverify_decimal_div`) no longer overflows a HUGEINT on DuckDB at a step of 19 decimal places, and runs at result scale 38. On DuckDB a step of more than 19 places is refused with a reason. In the SQL sverify writes for every engine, a decimal divisor of more than 18 digits is refused, with the hint to cast the divisor to `BIGINT` or to 18 digits ([#2844](https://github.com/AlexanderNenninger/substrait-lean/issues/2844)).
