### Pass input tables to a SQL model by name

`sv.sql(query, tables={"name": people})` reads the SQL table `name` from
`people`. Move inputs previously passed as keywords into the `tables` mapping.
This also allows tables named `dialect`, `semantics` and `tables`
([#3117](https://github.com/AlexanderNenninger/substrait-lean/issues/3117)).
