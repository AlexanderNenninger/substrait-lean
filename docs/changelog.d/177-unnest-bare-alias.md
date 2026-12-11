### The SQL lift reads a lateral UNNEST with a bare alias

`FROM t, UNNEST(l) AS u` is now read as DuckDB reads it: the column is named `u`, and `u` in the query is that column ([#177](https://github.com/AlexanderNenninger/substrait-lean/issues/177)). It was refused.
