### sverify-dbt reads `quote: true` columns

`sverify-dbt check` reads a column dbt quotes (`quote: true`) by its name, so its
tests are checked like any other. A test whose condition sverify rejects now
leaves out that test alone; before, it stopped the check of the whole project
([#3159](https://github.com/AlexanderNenninger/substrait-lean/issues/3159)).
