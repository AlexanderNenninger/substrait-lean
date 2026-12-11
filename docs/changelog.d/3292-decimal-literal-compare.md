### A decimal column compared with a constant is checked faster on DuckDB

DuckDB now compares a decimal column with an integer or decimal constant that fits the column's type in that type (`x < CAST(1 AS DECIMAL(15, 2))`), where it rounded the column through `TRUNC`, `HUGEINT` casts and `//` for every row. The four `lineitem` conditions of tpch-q01 take 7 ms at 100,000 rows instead of 82 ([#3292](https://github.com/AlexanderNenninger/substrait-lean/issues/3292)).
