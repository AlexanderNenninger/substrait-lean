# Install

[The README](../python/README.md#install) has the short form.

## Extras

The core verifies without an engine and writes DuckDB and Snowflake SQL.

| Group | Extra | Adds |
|---|---|---|
| Engines | `duckdb` | DuckDB, which runs plans and holds tables |
| | `polars` | Polars |
| | `spark` | Spark and its SQL; needs Java 17 or 21 |
| Data input and output | `delta` | Delta Lake sources and sinks |
| | `iceberg` | Iceberg sources and sinks |
| | `flight` | Arrow Flight, for `sverify.io.flight` |
| Integrations | `odcs` | ODCS contracts as YAML (JSON needs no extra) |
| | `openlineage` | the OpenLineage client, for `sverify.openlineage` |
| Development | `testing` | Hypothesis and pytest, for `sverify.testing` |
| Secrets | `secrets-aws`, `secrets-gcp`, `secrets-azure`, `secrets-keychain` | one secret backend each ([Credentials](how-to-credentials.md)) |

`all` installs every extra except the secret backends.

The engine extras install the engine packages with their runtimes. Without
`spark`, `report.to_sql("spark")` raises an error that names the extra;
[Engines and installs](engines.md#installing) says what each engine package
does without its runtime.

## Platforms

Wheels bundle the checker as a small native binary for Linux (x86_64,
aarch64) and macOS (arm64), Python 3.12 and later. Elsewhere (Windows, an
Intel Mac) the sdist's build stops with a message; use WSL2 or a Linux
container, or set `SVERIFY_BUILD_FROM_SOURCE=1` to build from source, which
needs [elan](https://github.com/leanprover/elan) and starts a full
`lake build` of every generated Lean module, minutes of work that can load
every core. Contributors with a built checker set
`SVERIFY_PREBUILT_CHECKER=<path to substrait-check>`, and an editable install
links it.

## Container image

[distribution/docker/Dockerfile](../distribution/docker/Dockerfile) builds an image with sverify and the
`delta`, `iceberg` and `duckdb` extras. No registry publishes it yet
([#770](https://github.com/AlexanderNenninger/sverify/issues/770)).
[The container image](image.md) says what is in it, how to build it and how to run `check` in it.

## Nightly builds

Each night, when `main` has changed, the
[`nightly` pre-release](https://github.com/AlexanderNenninger/sverify/releases/tag/nightly) gets its wheels, versioned
`<next minor>.dev<commits>+g<sha>`, so they sort after the latest release. They are not on PyPI:

```bash
# skip: installs software on the reader's machine
uv add "sverify>=0.8.0.dev0" --find-links https://github.com/AlexanderNenninger/sverify/releases/expanded_assets/nightly
pip install --pre sverify --find-links https://github.com/AlexanderNenninger/sverify/releases/expanded_assets/nightly
```

`uv add` records the version and drops the `--find-links` page, so add the
page to your `pyproject.toml`; `uv lock --upgrade-package sverify` then moves
to the latest nightly:

```toml
[tool.uv]
find-links = ["https://github.com/AlexanderNenninger/sverify/releases/expanded_assets/nightly"]
```

Each build's wheels stay on the release for 30 days, so a wheel's own URL pins
one build for that long. `--find-links` sees every build on the page and picks
the newest. Copy a URL from the release page:

```bash
# skip: installs software on the reader's machine
pip install "sverify @ https://github.com/AlexanderNenninger/sverify/releases/download/nightly/sverify-<version>-py3-none-<platform>.whl"
```
