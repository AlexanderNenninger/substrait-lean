### `sv.sql` takes its input tables as a mapping (breaking: `sv.sql(query, orders=orders)` is `sv.sql(query, tables={"orders": orders})`)

A SQL model's inputs are now one mapping, as `sv.verify` takes them, so a table
can be named `name`, `dialect`, `semantics` or `tables`. The keyword spelling
is removed with no alias and raises `TypeError`; a step inside `pipe`
is unchanged
([#3117](https://github.com/AlexanderNenninger/substrait-lean/issues/3117)).
