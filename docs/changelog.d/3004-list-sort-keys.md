### Polars and Spark refuse sorts on list keys

A sort on a key that holds a list could return other rows on Polars and Spark
than the reference, while the report said `exact`
([#3004](https://github.com/AlexanderNenninger/substrait-lean/issues/3004)): both
engines order a NULL element lowest
([Polars](../engines/polars/facts/polars-list-order-2.json),
[Spark](../engines/spark/facts/spark-list-order.json)), the reference greatest.
This covers `ORDER BY`, a window's order and an ordered `first`, `last` or
`array_agg`. Their writers now refuse such a key, and under `semantics="polars"`,
`"spark"` or `"substrait"` the report no longer calls the plan proved. DuckDB runs it as before.
