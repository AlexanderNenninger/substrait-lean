### A decimal quotient runs on DuckDB at every scale it verifies

A decimal divided by an integer (`sverify_decimal_div`) no longer overflows a HUGEINT on DuckDB at a step of 19 decimal places, and runs at result scale 38. A step of more than 19 places, or a decimal divisor of more than 18 digits, is refused with a reason ([#2844](https://github.com/AlexanderNenninger/substrait-lean/issues/2844)).
