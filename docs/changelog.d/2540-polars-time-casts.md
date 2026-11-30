### Polars runs more casts and time arithmetic

Polars runs `try_cast` of a double or an integer to an integer, a date's midnight as a timestamp, a timestamp plus a column interval, the difference of two timestamps in a unit, and a time of day plus an interval (wrapping past midnight) or truncated ([#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)).
