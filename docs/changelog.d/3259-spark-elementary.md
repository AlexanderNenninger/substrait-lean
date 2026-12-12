### Spark SQL: the elementary functions, `power` and `CAST(BIGINT AS DOUBLE)`

The Spark SQL lift reads `sqrt`, `exp`, `ln` (and `log` of one argument), `log10`,
`log2`, `sin`, `cos`, `tan`, `asin`, `acos`, `atan` and `CAST(BIGINT AS DOUBLE)`
under `semantics="spark"`, each through the generated table with its own domain
behaviour ([spark-math-domain](../engines/spark/facts/spark-math-domain.json)).
`power` lifts under `semantics="portable"` only; under `"spark"` it stays refused
until a fact pins its domain behaviour. A two-argument `LOG(base, x)` stays
refused, since SQLGlot reads it as it reads `log10(x)`
([#3259](https://github.com/AlexanderNenninger/sverify/issues/3259)).
