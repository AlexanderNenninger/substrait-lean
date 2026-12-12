# Checking a dbt project

<style>
main table, main .gd-table-scroll > table {
  table-layout: fixed; width: 100% !important; min-width: 0; font-size: 0.85rem;
}
main table th, main table td {
  overflow-wrap: anywhere; white-space: normal; vertical-align: top;
}
main table code { white-space: normal; }
main :not(pre) > code { font-size: 0.875em !important; line-height: inherit; }
main section.level2 {
  border-top: 1px solid var(--bs-border-color, #dee2e6);
  margin-top: 2.25rem; padding-top: 0.75rem;
}
</style>

Sverify-dbt proves a dbt project's data tests and model contracts before the models run, and lists the tests `dbt build` may skip. This page is for an analytics engineer with a DuckDB project (dbt-duckdb) or a Spark project (dbt-spark) who wants to see which of its tests hold on every run. It takes a compiled project, a Python 3.12 environment and a few minutes. The walkthrough uses DuckDB; a Spark project is checked the same way ([README, Adapters](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#adapters)).

Sverify-dbt is a prototype, as sverify is: the proofs and the code still need a human audit before anyone relies on their results.


# Install

Sverify-dbt is published with sverify at the same version, and its import fails on a mismatch ([`sverify_dbt/__init__.py`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/src/sverify_dbt/__init__.py)).

``` bash
# skip: installs software on the reader's machine
pip install sverify-dbt dbt-duckdb
```


# Check a project

Compile the project, then check it. The catalog gives sverify-dbt each column's type, and `--full-refresh` makes the compiled SQL of an incremental model read its inputs in place of `{ this }`:

``` bash
# skip: needs a dbt project
dbt docs generate
dbt compile --full-refresh
sverify-dbt check .
```

Without `target/catalog.json`, sverify-dbt takes types from each column's `data_type` in the YAML. It refuses a model whose inputs have no type, and an incremental model compiled without `--full-refresh` ([README, Usage](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#usage)).

The sample project [`examples/shop`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/examples/shop/README.md) covers each outcome. Its check prints, for five of its models:

``` text
stg_orders (models/staging/stg_orders.sql)
  proved before the model runs (dbt build may skip them):
    not_null(order_id)
    unique(order_id)
    not_null(customer_id)
    accepted_values(status)
    dbt_utils.accepted_range(amount)

customer_revenue_by_category (models/marts/customer_revenue_by_category.sql)
  not proved (dbt build still runs them):
    dbt_utils.accepted_range(books): it holds in sverify's portable semantics, and DuckDB sets nan_creation, float_overflow differently, which the proof does not cover yet, and may compute other values at sum_order
  contract: columns and types match
    primary_key(customer_id): proved
  note: rows may tie in an ORDER BY of a window or ordered aggregate, so DuckDB picks the order: a test that depends on it is not proved

orders_with_city (models/marts/orders_with_city.sql)
  proved before the model runs (dbt build may skip them):
    not_null(order_id)
    unique(order_id)

org_depth (models/marts/org_depth.sql)
  refused: sverify cannot read WITH RECURSIVE yet (#320)

subscription_arr (models/marts/subscription_arr.sql)
  proved before the model runs (dbt build may skip them):
    dbt_utils.accepted_range(arr)
```

The block is a copy of the sample output in the README, which a test compares with each model's block of a run ([`test_check.py`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/tests/test_check.py)). Read it by model:

- `stg_orders`: five tests are proved. `dbt build` may skip them.
- `customer_revenue_by_category`: the `books` range is not proved, because DuckDB leaves the order of a sum of doubles open, so `dbt build` still runs it. The contract matches and its `primary_key` is proved, since the key reads no sum.
- `org_depth`: the model is refused, and the message names the construct.


# Skip the proved tests

`--selectors` adds a selector named `sverify_proved` to the project's `selectors.yml` and keeps the selectors already there. `dbt build` then leaves out the tests it selects:

``` bash
# skip: needs a dbt project
sverify-dbt check . --selectors
dbt build --exclude selector:sverify_proved
```

A proved test holds on every run whose inputs pass their tests, where DuckDB computes as its profile states ([what is trusted](../design/trusted-base.md)). Sverify-dbt measured the saving on two public projects: [jaffle_shop](https://github.com/AlexanderNenninger/sverify/blob/main/docs/dbt-measurements.md#jaffle_shop-with-source-assumptions) and Cal-ITP's warehouse, in [the measurements](https://github.com/AlexanderNenninger/sverify/blob/main/docs/dbt-measurements.md).


# Add the tests that let it prove more

`sverify-dbt suggest` prints, as a dbt properties file, the tests that would let sverify prove more. Each has its reason as a comment. `--output FILE` writes it. Merge the YAML into the project by hand and tighten any bound where your data allows ([what sverify proves of the shop project](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/examples/shop/PROOF-STATUS.md) shows one).

``` bash
# skip: needs a dbt project
sverify-dbt suggest .
```


# Options of `check`

Sverify-dbt reads `target/manifest.json` from the project's directory (`.` by default).

| Option | What it does |
|----|----|
| `--select MODEL ...` | Reports on these models; their upstream models are checked too. Not with `--selectors`, which needs the whole project |
| `--format text\|json\|github\|sarif\|junit` | How to print the result (default [text](../reference/types.Needed.md#sverify.types.Needed.text)): `json` is the document of [`sverify check --format json`](https://github.com/AlexanderNenninger/sverify/blob/main/python/src/sverify/schemas/cli.schema.json), with each model as an item; [github](../reference/cli.github.md#sverify.cli.github) is one annotation per finding on the model's file, [sarif](../reference/cli.sarif.md#sverify.cli.sarif) a code-scanning log, [junit](../reference/cli.junit.md#sverify.cli.junit) a suite per model |
| `--selectors [FILE]` | Adds the selector `sverify_proved` to `FILE` (default `selectors.yml`, relative to the project) |
| `--counterexamples N` | Small inputs to try per unproved test (default 200; 0 skips the search) |
| `--timeout SECONDS` | Seconds for the whole project check (default `$SVERIFY_TIMEOUT`, else no limit) |
| `--memory-limit SIZE` | DuckDB's memory limit, such as `2GB` (default `$SVERIFY_MEMORY_LIMIT`) |
| `--fail-on` | When to exit 1: [contract](../reference/io.Sink.md#sverify.io.Sink.contract) (the default), [unproved](../reference/Report.unproved.md#sverify.Report.unproved), [refused](../reference/types.Route.md#sverify.types.Route.refused) or `never`; see below |
| `--target-path` | The target directory, if not `target` |

`suggest` takes `--select`, `--target-path` and `--output`.


## Exit codes

The exit code of `check` follows `sverify check` ([`sverify.cli.ExitCode`](https://github.com/AlexanderNenninger/sverify/blob/main/python/src/sverify/cli/_common.py)), from the best to the worst:

| Code | Meaning |
|----|----|
| 0 | Nothing failed the `--fail-on` level |
| 1 | Something is not proved at that level |
| 2 | Usage: no manifest, an unknown model, an adapter no installed profile reads |
| 3 | A model is refused under `--fail-on refused`, or the check is unsupported |
| 5 | Past `--timeout` or `--memory-limit` |
| 8 | An error, such as a missing checker or an I/O failure, with its message on stderr |

`--fail-on` sets what exits 1:

- [contract](../reference/io.Sink.md#sverify.io.Sink.contract): a contract that does not match, an enforced constraint not proved, or a refused model whose enforced contract sverify could not check;
- [unproved](../reference/Report.unproved.md#sverify.Report.unproved): all of that, and any test not proved;
- [refused](../reference/types.Route.md#sverify.types.Route.refused): all of that, and exit 3 for a refused model;
- `never`: always 0.


# How verdicts map to dbt tests

Each model is checked on its own, the way dbt builds it, under DuckDB's profile ([README, How a project becomes contracts](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#how-a-project-becomes-contracts)).

| In dbt | In sverify | Verdicts |
|----|----|----|
| A test on what a model reads (a [ref](../reference/io.Secret.md#sverify.io.Secret.ref) or a [source](../reference/io.Sink.md#sverify.io.Sink.source)) | A precondition, [requires](../reference/ContractedTransform.md#sverify.ContractedTransform.requires) | Not reported: `dbt build` runs it first and skips the models downstream of a failure |
| A test on the model | A postcondition, `ensures` | [proved](../reference/types.Meaning.md#sverify.types.Meaning.proved), `not_proved` or `not_checked` |
| An enforced contract's columns and types | Compared with the model's result | `columns and types match`, or each mismatch |
| An enforced contract's constraints (`not_null`, [unique](../reference/unique.md#sverify.unique), `primary_key`, `check`) | Postconditions | [proved](../reference/types.Meaning.md#sverify.types.Meaning.proved), `not_proved` or `not_checked` |

The verdicts of a test ([`result.py`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/src/sverify_dbt/result.py)):

- [proved](../reference/types.Meaning.md#sverify.types.Meaning.proved): it holds on every run whose inputs pass their tests. `dbt build` may skip it, unless it is a test of an incremental model whose runs the proof does not cover; then the report lists it as proved for the full refresh and `dbt build` still runs it.
- `not_proved`: it may fail, or sverify lacks a precondition. The report gives the reason, a counterexample where the search finds one, and the tests on the inputs under which it would hold. `dbt build` still runs it.
- `not_checked`: sverify-dbt leaves it to dbt, such as a singular test, a unit test, a test of the model as a whole or a regex test with flags.
- Refused: the model is not read at all (`WITH RECURSIVE`, a Python model, a table that is no [ref](../reference/io.Secret.md#sverify.io.Secret.ref) or [source](../reference/io.Sink.md#sverify.io.Sink.source)), with the construct named. Its tests are not checked.

A test with severity `warn`, or with thresholds (`error_if`, `fail_calc`), lets the build go on, so it counts as a precondition only once it is proved. The [README's table](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#how-a-project-becomes-contracts) lists the dbt, dbt_utils, dbt_expectations and dbt_constraints tests sverify-dbt reads and the condition each states.


# In CI

The [check action](https://github.com/AlexanderNenninger/sverify/blob/main/distribution/github-action/README.md) takes a project's directory as a target, uploads the SARIF and lists the proved tests in the job summary. [`examples/jaffle_shop_ci`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/examples/jaffle_shop_ci/README.md) runs it on jaffle_shop.


# From Python

``` python
# skip: needs a compiled dbt project at path/to/project
import sverify_dbt

result = sverify_dbt.check("path/to/project")
print(result)
result["stg_orders"].by_status("proved")
result.write_selectors("path/to/project/selectors.yml")
```

The public names are in `sverify_dbt.__all__` ([`__init__.py`](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/src/sverify_dbt/__init__.py)).


# Limits

- Generic data tests only. Singular tests and unit tests (`given`/`expect`) are listed as not checked.
- A model is refused where sverify cannot read its SQL (`WITH RECURSIVE`), where it reads a table that is no [ref](../reference/io.Secret.md#sverify.io.Secret.ref) or [source](../reference/io.Sink.md#sverify.io.Sink.source), where its inputs have no column types, and for Python models.
- Sverify tracks the strings of a column while they are few (up to 64). Tests on what is inside a string (`LIKE`, regexes, lengths) are proved where the same test holds upstream and the column passes through ([the contracts guide](../examples/how-to-contracts.md#contracts)). A regex test with `flags` is not checked.
- A table or view is checked. An incremental model is checked as its full refresh, and its tests are skippable only under [merge](../reference/profiles.Runtime.md#sverify.profiles.Runtime.merge) or `delete+insert` on a `unique_key` that a proved [unique](../reference/unique.md#sverify.unique) test names. An ephemeral model is inlined, and a snapshot is an input only ([README, Limits](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#limits)).
- Only tests carry from one model to the next. A key sverify proves of a model's result, and no test states, is unknown downstream.
- A model whose proof needs a precondition no test states, such as a bound that rules out an overflow, stays unproved and the report names the test to add.
- The `duckdb` and `spark` adapters, each at the version its facts probe ([DuckDB's facts](https://github.com/AlexanderNenninger/sverify/blob/main/engines/duckdb/facts/README.md), [Spark's facts](https://github.com/AlexanderNenninger/sverify/blob/main/engines/spark/facts/README.md)). Spark's lift reads fewer functions than DuckDB's ([\#866](https://github.com/AlexanderNenninger/sverify/issues/866)), and on Spark a test's own SQL is checked within a small subset ([README, Adapters](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#adapters)). A profile plugin adds other adapters ([\#2450](https://github.com/AlexanderNenninger/sverify/issues/2450)).

The replay of dbt-utils, dbt-expectations, dbt-tests-adapter and dbt-core's functional tests records every outcome beside dbt's own result, and no test sverify-dbt proves fails in dbt's run ([README, Evidence](https://github.com/AlexanderNenninger/sverify/blob/main/dbt/README.md#evidence)).


# Next

[The tour's eighth notebook](https://github.com/AlexanderNenninger/sverify/blob/main/docs/notebooks/08_dbt.py) walks through a counterexample and its fix in a small dbt project. [Checking without running](../examples/how-to-command-line.md) covers `sverify check`, whose formats and exit codes `sverify-dbt check` shares.
