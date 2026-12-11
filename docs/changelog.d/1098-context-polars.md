### `ibis.now()` under Polars says why it stays refused

Under `semantics="polars"`, or on tables bound to Ibis's Polars backend,
`ibis.now()` and `ibis.today()` stay refused, and the message now names the
reason: Ibis's Polars backend gives each call in a query a value of its own,
where the context source holds one
([polars-current-timestamp-per-query](../engines/polars/facts/polars-current-timestamp-per-query.json),
[#1098](https://github.com/AlexanderNenninger/substrait-lean/issues/1098)).
Polars's own SQL gives one value per query.
