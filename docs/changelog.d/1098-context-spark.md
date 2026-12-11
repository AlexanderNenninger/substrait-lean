### `CURRENT_TIMESTAMP` and `CURRENT_DATE` under Spark

Spark gives `current_timestamp()`, `now()` and `current_date()` one value per
query, fixed by its optimizer
([spark-current-timestamp-per-query](../engines/spark/facts/spark-current-timestamp-per-query.json)).
So `ibis.now()` and `ibis.today()` read the context under `semantics="spark"`
and on PySpark tables, as under DuckDB's: Ibis's PySpark backend writes them
as `CURRENT_TIMESTAMP()` and `CURRENT_DATE`. Spark's SQL lift reads these
functions from the context as well, and refuses them only for their types: it
reads no dates or timestamps yet
([#866](https://github.com/AlexanderNenninger/substrait-lean/issues/866)).

An engine's plugin names the fact this rests on, `ProfilePlugin.context_fact`.
`PLUGIN_API` is 6: engine packages need the same release.
