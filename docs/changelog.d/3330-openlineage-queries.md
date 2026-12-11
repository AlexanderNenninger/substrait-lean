### `openlineage` verifies the SQL of other jobs

`openlineage.read(...).queries()` returns each query a job ran, from the `sql`
job facet and its input datasets' `schema` facets, for dbt-ol and Airflow
events; `sverify.verify` takes a `Query`, proves it with the front-end of its
dialect, and refuses a dialect sverify does not lift by name.
`openlineage.read(url)` reads the events a Marquez server holds
([#3330](https://github.com/AlexanderNenninger/sverify/issues/3330)).
