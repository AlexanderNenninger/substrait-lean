# <picture><source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/AlexanderNenninger/sverify/main/python/assets/logo-dark.svg"><img src="https://raw.githubusercontent.com/AlexanderNenninger/sverify/main/python/assets/logo.svg" alt="" width="40" height="40"></picture> sverify-dbt

> Sverify-dbt is a working prototype, and so is sverify, which it builds on.
> Their proofs and code still need a human audit before anyone relies on their
> results.

Sverify-dbt proves a dbt project's data tests and model contracts before
the models run. It reads the project after `dbt compile`, checks each
model's compiled SQL with [sverify](https://alexandernenninger.github.io/sverify/)
against the tests on the models and sources it reads. It reports per model
which tests hold on every run, which may fail and why, and which source
tests would let it prove more. `dbt build` can leave out the tests it
proves. It reads dbt-duckdb and dbt-spark projects.

## Install

Sverify-dbt is published with sverify, at the same version:

```bash
# skip: installs software on the reader's machine
pip install sverify-dbt dbt-duckdb
```

A dbt-spark project also needs `sverify-spark`
([adapters](https://alexandernenninger.github.io/sverify/dbt/dbt-reference.html#adapters)).

## Check a project

Compile the project, then check it:

```bash
# skip: needs a dbt project
dbt docs generate
dbt compile --full-refresh
sverify-dbt check .
```

On the sample project in [`examples/shop`](examples/shop), one model's block:

```text
stg_orders (models/staging/stg_orders.sql)
  proved before the model runs (dbt build may skip them):
    not_null(order_id)
    unique(order_id)
    not_null(customer_id)
    accepted_values(status)
    dbt_utils.accepted_range(amount)
```

To leave the proved tests out of a build, write the selector `sverify_proved`
and exclude it:

```bash
# skip: needs a dbt project
sverify-dbt check . --selectors
dbt build --exclude selector:sverify_proved
```

The docs site has the rest:

- [Checking a dbt project](https://alexandernenninger.github.io/sverify/dbt/how-to-dbt.html):
  a check of the sample project and its output, skipping the proved tests,
  the options and exit codes, CI and Python;
- [What sverify-dbt reads](https://alexandernenninger.github.io/sverify/dbt/dbt-reference.html):
  the adapters, each dbt test it reads with its condition, materializations,
  limits, and the replay of dbt's own suites;
- [Measurements on public dbt projects](https://alexandernenninger.github.io/sverify/dbt/dbt-measurements.html):
  tests proved and test queries skipped;
- [The API reference](https://alexandernenninger.github.io/sverify/packages/01-sverify-dbt.html).

## Development

```bash
# skip: builds or tests the repository, which needs elan and takes minutes
cd dbt
uv sync
uv run pytest
```

`dbt/` is a member of the repository's uv workspace (the root
`pyproject.toml`): `uv sync` here installs sverify-dbt and its dev tools into
the root `.venv`, from the root `uv.lock`, with the sverify of this checkout
(`../python`) and the checker its build hook links or builds.

The tests compile the sample project and a few small ones with dbt's own runner. CI runs them, then the check of
`examples/shop`, and `dbt build` without the proved tests (the `dbt` job of
[ci.yml](../.github/workflows/ci.yml)). `python -m sverify_dbt.replay`
re-records the replay of dbt's suites in [`replay/`](replay/).
[The notes on sverify's API](API-NOTES.md) list what building on sverify's
public API showed.
