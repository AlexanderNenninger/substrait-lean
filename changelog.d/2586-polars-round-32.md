### Polars runs `round(x, d)` up to 32 digits

`round(x, d)` of a double runs on Polars for `0 ≤ d ≤ 32`, up from 22: Polars's multiplier is the reference's `10^d` there ([polars-round-digits](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-round-digits.json)). A negative `d`, or `d > 32`, is still refused, naming the fact ([#2586](https://github.com/AlexanderNenninger/substrait-lean/issues/2586)).
