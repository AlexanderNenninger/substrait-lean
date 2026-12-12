### Spark SQL lifts `sign` of a double

`sign(x)` and `signum(x)` of a `DOUBLE` now lift from Spark SQL, as Spark computes them:
`-1.0` or `1.0`, and NaN and either zero as given
([spark-sign](../engines/spark/facts/spark-sign.json), [#3259](https://github.com/AlexanderNenninger/sverify/issues/3259)).
`sign` of an integer, which Spark gives as a `DOUBLE`, stays refused.
