### The dbt replay runs dbt-core's sources tests

The dbt replay gives dbt-core's functional tests the environment variable and
`--vars` their fixtures set, so dbt-core's ledger now proves 34 tests (was 22)
and reads 34 input tests (was 3), none unsound. A project dbt itself refuses is
listed under `unextracted` with dbt's own error, without its temporary path,
and the adapter suite's ledger names its release commit
([#859](https://github.com/AlexanderNenninger/substrait-lean/issues/859)).
