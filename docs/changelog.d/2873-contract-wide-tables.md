### Faster checks of plans that read one table many times

The checker keeps one entry per table in a request and works out what it knows of
each table once, where it did so again at every read of the table. A `describe()`
of a wide table reads it once per column, so its check gains the most
([#2873](https://github.com/AlexanderNenninger/sverify/issues/2873)).
