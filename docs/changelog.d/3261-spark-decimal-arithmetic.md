### Spark SQL reads decimal arithmetic, comparisons and keys

`sverify_spark`'s SQL front end reads `+`, `-`, `*` and `%` of decimals, typed as Spark types them, and raises past the result's precision as Spark does under ANSI mode ([#3261](https://github.com/AlexanderNenninger/sverify/issues/3261), [spark-decimal-arith](../engines/spark/facts/spark-decimal-arith.json), [spark-decimal-modulus](../engines/spark/facts/spark-decimal-modulus.json)). An integer beside a decimal counts as Spark counts it: an `INT` as 10 digits, a `BIGINT` as 20, a literal as its own ([spark-decimal-int-literal-digits](../engines/spark/facts/spark-decimal-int-literal-digits.json)). A decimal literal is typed by its unscaled digits, so `0.5` is a `DECIMAL(1, 1)`.

It also reads:
- negation up to 34 digits ([spark-decimal-negate](../engines/spark/facts/spark-decimal-negate.json));
- comparisons, `IN`, join keys and set operations where the common type fits 38 digits ([spark-decimal-compare-scale](../engines/spark/facts/spark-decimal-compare-scale.json));
- `GROUP BY`, `DISTINCT`, `min`, `max` and `ORDER BY` of a decimal.

A result past 38 digits whose scale is more than 6 stays refused, since Spark cuts its scale and rounds. So does `/` of a decimal, which waits for the reference's decimal quotient ([#27](https://github.com/AlexanderNenninger/sverify/issues/27)), and `avg` of a decimal, which waits for the lift of Spark's partial sums ([#3260](https://github.com/AlexanderNenninger/sverify/issues/3260)).
