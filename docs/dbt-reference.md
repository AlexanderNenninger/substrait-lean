# What sverify-dbt reads

Sverify-dbt reads a dbt project's compiled SQL, its data tests and its enforced contracts, and checks each model with [sverify](https://alexandernenninger.github.io/sverify/). Here are the adapters it reads, the condition each dbt test states, and what it leaves to dbt. [Checking a dbt project](how-to-dbt.md) walks through a check.

## Adapters

Sverify-dbt reads a project whose adapter has a SQL front-end in an installed sverify profile (`sverify.profiles.ProfilePlugin.sql`, matched by the manifest's `adapter_type`). It refuses any other adapter and names the ones it reads. Sverify ships two:

| Adapter | Read as | Verified under | Column types of a model |
|---|---|---|---|
| `duckdb` (dbt-duckdb) | DuckDB's SQL | DuckDB's profile (`semantics="duckdb"`) | DuckDB's, from a scratch database |
| `spark` (dbt-spark) | Spark's SQL, through the Spark lift | Spark's profile (`semantics="spark"`) | the lift's, as Spark names them |

A dbt-spark project needs Spark's front-end beside sverify-dbt (`pip install sverify-dbt sverify-spark`); its lift runs without a JVM. The Spark lift reads the SQL as Spark 4.3 does under the settings of [Spark's profile](https://github.com/AlexanderNenninger/sverify/blob/main/engines/spark/facts/README.md), and refuses a function no Spark fact covers yet ([#3499](https://github.com/AlexanderNenninger/sverify/issues/3499)).

On Spark, a test's own SQL (an `expression_is_true` expression, a `where`, a `check` constraint) is checked only within a subset: columns, literals, comparisons, `AND`, `OR`, `NOT`, `IS`, `IN`, `BETWEEN`, `+`, `-`, `*` and `coalesce`. Those read alike in DuckDB's SQL, the language of sverify's conditions; dbt still runs any other.

The `databricks` adapter is refused: Databricks SQL's defaults are not the settings Spark's profile reads. A profile plugin from outside adds an adapter by registering a SQL front-end whose dialect is the adapter's name ([#2450](https://github.com/AlexanderNenninger/sverify/issues/2450), [engines from outside](how-to-engine-from-outside.md)).

## How a project becomes contracts

Each model is checked on its own, the way dbt builds it. Its compiled SQL is `sverify.verify`'s query over its `ref`s and `source`s, under the engine's profile ([adapters](#adapters)). The column types of a `ref` or `source` come from `target/catalog.json` when `dbt docs generate` wrote one. Without it they come from the `data_type`s in the YAML, a seed's `column_types` among them. A model's own types are the engine's types for its SQL.

- The tests on what a model reads are its preconditions (`requires`). `dbt build` runs them first and skips the models downstream of a failure, so they hold whenever the model runs. A test with severity `warn`, or with thresholds (`error_if`, `fail_calc`), lets the build go on, and counts only once it is proved.
- The model's own tests are its postconditions (`ensures`). A proved test holds on every run whose inputs pass their tests, where the engine computes as its profile states ([what is trusted](trusted-base.md)).
- An enforced contract (`contract: {enforced: true}`) is checked before dbt's own check at build time. Its columns and types are compared with the model's result, and its constraints (`not_null`, `unique`, `primary_key`, `check`) are postconditions.

A proved test rests on the theorems `contract_sound_profile` and `keys_sound_profile`, applied to the model's SQL as sverify reads it ([the proof map](proofs.md)). How sverify reads SQL, and DuckDB's match to its profile, are tested, not proved ([what is trusted](trusted-base.md)).

Only tests carry from one model to the next. A key that sverify proves of a model's result, but that no test states, is unknown to the models downstream; add the test and it carries.

When the proof needs a precondition no test states, such as a bound that rules out an overflow, the model's tests stay unproved and the report lists the test to add under `needs`, as YAML for the input's column (sverify's `Report.needs`). `sverify-dbt suggest` prints them as a properties file.

## Tests sverify-dbt reads

| Test | Condition on each row |
|---|---|
| `not_null`, `dbt_expectations.expect_column_values_to_not_be_null` | `c IS NOT NULL` |
| `accepted_values`, `dbt_expectations.expect_column_values_to_be_in_set` | `c IS NULL OR c IN (...)` |
| `dbt_expectations.expect_column_values_to_not_be_in_set` | `c IS NULL OR c NOT IN (...)` |
| `dbt_utils.accepted_range`, `dbt_expectations.expect_column_values_to_be_between` | `c IS NULL OR (c >= min AND c <= max)`, strict where the test says |
| `dbt_utils.not_accepted_values` | `c IS NULL OR c NOT IN (...)` |
| `dbt_utils.not_empty_string` | `c IS NULL OR trim(c) <> ''` |
| `dbt_expectations.expect_column_values_to_[not_]match_regex[_list]` | `c IS NULL OR regexp_matches(c, re)`, joined by `match_on` (any or all) |
| `dbt_expectations.expect_column_values_to_[not_]match_like_pattern[_list]` | `c IS NULL OR c LIKE p`, joined by `match_on` |
| `dbt_expectations.expect_column_value_lengths_to_equal`, `…_to_be_between` | `c IS NULL OR length(c) …` |
| `dbt_expectations.expect_column_pair_values_A_to_be_greater_than_B`, `…_values_to_be_equal` | `coalesce(A > B, TRUE)`, `coalesce(A = B, TRUE)` |
| `dbt_utils.expression_is_true` | `coalesce(expression, TRUE)` |
| `unique`, `dbt_expectations.expect_column_values_to_be_unique` | a key (`sv.unique`) |
| `dbt_utils.unique_combination_of_columns`, `dbt_expectations.expect_compound_columns_to_be_unique` | a key over the columns |
| `relationships` | a foreign key (`sv.references`), as a precondition only |
| `dbt_constraints.primary_key` | each column `IS NOT NULL`, and a key over the columns |
| `dbt_constraints.unique_key` | a key over the columns |
| `dbt_constraints.foreign_key` | a foreign key over the columns, as a precondition only |

NULLs pass each test, as they do in dbt. A test's `where` config and dbt-expectations' `row_condition` limit the condition to the rows they keep.

dbt's `unique` lets NULLs repeat, while a key counts them as one value, so a `unique` test is a precondition only on a column a `not_null` test covers too. dbt_constraints' `unique_key` groups its columns, so NULLs are one key there as in a key, and it needs no `not_null` test.

## Materializations

- A table or view is checked.
- An incremental model is checked as its full refresh, as `dbt compile --full-refresh` renders it; its `is_incremental()` block is taken to only filter that query. A plain `dbt compile` after a `dbt run` renders the block, which reads `{{ this }}`, and sverify-dbt refuses it and asks for `--full-refresh`.
- An incremental model's tests are skippable (`--selectors`) only under `merge` or `delete+insert` on a `unique_key` that a proved `unique` test names. Then the row-level tests (`not_null`, `accepted_values`, `accepted_range`, `expression_is_true`) are skippable, and `unique` over that key or more columns. Its other proved tests are listed as proved for the full refresh, and `dbt build` still runs them.
- An ephemeral model is inlined, so its readers are read through it. It prints a note, and no test runs on it.
- A snapshot is an input only.
- A Python model is refused.

## Limits

- Generic data tests only. Singular tests and unit tests (`given`/`expect`) are listed as not checked.
- A model is refused, with the reason named, where:
  - sverify cannot read its SQL, such as `WITH RECURSIVE`;
  - it reads a table that is no `ref` or `source`;
  - its inputs have no column types.
- Sverify tracks a column's strings while they are few (up to 64), from constants, `IN` lists, `=` and `<>` filters, `CASE`, `COALESCE` and `UNION ALL`, which proves `accepted_values` there. What is inside a string (`LIKE`, regexes, lengths) is not tracked, so those tests are proved where the same test holds upstream and the column passes through ([the contracts guide](how-to-contracts.md#contracts)).
- Sverify reads no regex flags, so a regex test with `flags` is not checked.

## Replay of dbt's own suites

`python -m sverify_dbt.replay` builds these projects with dbt on DuckDB:

- the integration projects of dbt-utils 1.4.1 and dbt-expectations 0.10.10;
- the projects of the pytest classes in dbt-tests-adapter 1.20.0;
- the projects of dbt-core v1.12.6's functional tests with tests or contracts (constraints, contracts, data tests, incremental schema tests, primary keys, schema tests, sources).

It checks them with sverify-dbt and records every test, and every constraint of an enforced contract, beside dbt's own result, in [`dbt/replay/`](https://github.com/AlexanderNenninger/sverify/tree/main/dbt/replay) ([#859](https://github.com/AlexanderNenninger/sverify/issues/859)). No test sverify-dbt proves fails in dbt's run.

| Source | Proved | Not proved | Not checked | Refused | Inputs |
|---|---|---|---|---|---|
| dbt-utils 1.4.1 | 3 | 13 | 46 | 14 | 37 |
| dbt-expectations 0.10.10 | 0 | 33 | 9 | 115 | 0 |
| dbt-tests-adapter 1.20.0 | 37 | 11 | 98 | 10 | 13 |
| dbt-core v1.12.6 | 34 | 12 | 46 | 35 | 34 |

These projects test macros more than they model data. Most of their tests compare two relations or match patterns with flags, which sverify-dbt leaves to dbt by design. Most of dbt-expectations' models cast to float32, which the Lean model does not cover ([#417](https://github.com/AlexanderNenninger/sverify/issues/417)), or use `random()`. Every refusal and test not checked names its issue or the reason it is by design ([`constructs.json`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/replay/constructs.json)). dbt-core's refusals are mostly tables its suite creates outside dbt, which no `ref()` or `source()` names.

Each ledger lists under `unextracted` what the replay leaves out: classes whose fixtures need a running warehouse, abstract bases, and projects dbt itself refuses, with dbt's error. Most of those dbt-core projects are invalid on purpose. CI's `dbt` job replays the suites, and a test sverify-dbt proves that fails in dbt's own run fails the job.

## Next

[Checking a dbt project](how-to-dbt.md) runs a check and skips the proved tests. [The measurements](dbt-measurements.md) give the tests proved and the test queries skipped on public projects.
