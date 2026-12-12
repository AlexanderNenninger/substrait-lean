### sverify-dbt checks dbt-spark projects

`sverify-dbt check` reads a project on any adapter whose SQL an installed sverify profile reads, matched by the manifest's `adapter_type`, and refuses any other with the list of those it reads. Spark (`spark`, dbt-spark) is the first beside DuckDB: its models are read by the Spark lift and verified under Spark's profile, and their column types come from the lift. A test's own SQL on Spark is checked within a small subset that reads alike in DuckDB's SQL ([sverify-dbt's README, Adapters](../dbt-reference.md#adapters)). `databricks` is refused. A profile plugin from outside adds an adapter by registering a SQL front-end named after it ([#2450](https://github.com/AlexanderNenninger/sverify/issues/2450), [#866](https://github.com/AlexanderNenninger/sverify/issues/866)).

In `--format json`, each model's column types of its compiled SQL are `types`, in its engine's names, where they were `duckdb_types`.
