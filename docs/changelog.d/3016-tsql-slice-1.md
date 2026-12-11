### T-SQL for the Fabric Warehouse, first slice

`sverify-fabric` adds the `tsql` dialect to `sverify.sql` and the CLI
([#3016](https://github.com/AlexanderNenninger/substrait-lean/issues/3016)).
It reads single-table `SELECT … WHERE` queries with integer `+`, `-`, `*`
and `%`, Kleene logic, integer comparisons and string `=`, each from a fact in
[`engines/fabric/facts/`](../engines/fabric/facts/), and refuses everything
else, naming #3016. Plans read from T-SQL are verified under the reference.
