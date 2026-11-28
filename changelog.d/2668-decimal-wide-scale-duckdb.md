### DuckDB: decimals of scale 20 or more compare and average without an overflow

On DuckDB, comparing decimals of different scales, or an integer with a decimal, and a decimal `AVG` raised an overflow whenever one side had a scale of 20 or more (`DECIMAL(38, 20)` against `DECIMAL(38, 2)`), where the plan states a value. Sverify now writes the decimal's unscaled integer in two parts that each fit 38 digits, at every scale ([#2668](https://github.com/AlexanderNenninger/substrait-lean/issues/2668)).
