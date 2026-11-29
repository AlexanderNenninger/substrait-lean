### The written SQL carries only the columns it reads

The SQL sverify writes for DuckDB, Spark and Snowflake listed every column of a table at every step above it, so its size grew with the table's width times the plan's steps. It now writes only the columns something above reads. The check of a wide table's assumed preconditions shrinks most: for Ibis's `describe()` of 400 columns the check's SQL is 2.2 MB, and the run peaks at 2.3 GB, where before it ran out of an 8 GB cap ([#2821](https://github.com/AlexanderNenninger/substrait-lean/issues/2821)).
