### A USING key the join's left side holds twice is refused

The SQL lift refuses a USING or NATURAL join whose key names a column that more than one
earlier table holds, as DuckDB does: after `a JOIN b USING (k)`, `JOIN c USING (x)` could
join on `a.x` or `b.x`. Before, the lift read one of them, so sverify could prove a query
DuckDB won't run ([#3206](https://github.com/AlexanderNenninger/substrait-lean/issues/3206)).
The message names the column; join with ON and name the table instead.
