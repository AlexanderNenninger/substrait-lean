### Spark runs group_concat

Spark runs `group_concat` (SQL `string_agg`), ordered or not, grouped or over a window, with its own `string_agg`: NULLs skipped, NULL without values, and the strings in the measure's order ([spark-string-agg](../engines/spark/facts/spark-string-agg.json), [#2540](https://github.com/AlexanderNenninger/substrait-lean/issues/2540)).
