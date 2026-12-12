### `sum` of integers and integer casts in Spark SQL

Spark's SQL lift reads `sum` of a `TINYINT`, `SMALLINT`, `INT` or `BIGINT`,
a `BIGINT` as Spark types it
([spark-sum-int](../engines/spark/facts/spark-sum-int.json)), and `avg` of a
decimal at Spark's `DECIMAL(p + 4, s + 4)`. Spark adds in 64 bits (or 38
digits for a decimal) and raises at a partial sum that passes them, which
depends on the order of the rows. The plan states the sums of the positive
and of the negative values, which pass the limit exactly where some order
does, and the report names that cause and its fact. A decimal `sum` past
`DECIMAL(28, s)` is read the same way instead of refused.

A `CAST` between integers raises where the value doesn't fit, as Spark's does
under ANSI ([spark-cast-int-narrow](../engines/spark/facts/spark-cast-int-narrow.json)).
A string constant cast to an integer is Spark's value, and refused where Spark
raises; a string column cast to an integer is refused, since Spark parses it
differently from the reference
([spark-cast-string](../engines/spark/facts/spark-cast-string.json)).
