### A pipeline stores only the columns its views read

A pipeline's stored copy of an Arrow-fed source now keeps only the columns its views and preconditions read. Rows equal on those columns are stored once. That cuts the stored input of a join by 25–30%. DuckDB's store drops the other columns, and Polars's and Spark's Parquet parts store them as NULL. A view added after the first refresh that reads a column the store no longer keeps is refused; add every view before the first refresh ([#1329](https://github.com/AlexanderNenninger/substrait-lean/issues/1329)).
