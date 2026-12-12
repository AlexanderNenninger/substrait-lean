# Install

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

[The README](https://github.com/AlexanderNenninger/sverify/blob/main/python/README.md#install) has the short form.


# Extras

The core verifies without an engine and writes DuckDB and Snowflake SQL. `sverify[spark]` adds Spark SQL: without it, `report.to_sql("spark")` raises an error that names the extra. The extras:

- `duckdb`, `polars` and `spark` (needs Java 17 or 21), the engines;
- `delta` and `iceberg`, the table formats;
- `flight`, Arrow Flight for `sverify.io.flight`;
- `testing`, Hypothesis and pytest for `sverify.testing`;
- `odcs`, ODCS contracts as YAML (JSON needs no extra);
- `openlineage`, the OpenLineage client for `sverify.openlineage`;
- `secrets-aws`, `secrets-gcp`, `secrets-azure` and `secrets-keychain`, the secret backends ([Credentials](how-to-credentials.md));
- `all`, every extra above except the secret backends.

The `polars` and `spark` extras install the engine packages `sverify-polars` and `sverify-spark` with their runtimes; either package alone (`pip install sverify-spark`) verifies under its engine's semantics and writes its SQL without the runtime. Sverify finds every installed engine through its plugin ([sverify.profiles.ProfilePlugin](../reference/profiles.ProfilePlugin.md#sverify.profiles.ProfilePlugin), the entry-point group `sverify.profiles`).


# Platforms

Wheels bundle the checker as a small native binary for Linux (x86_64, aarch64) and macOS (arm64), Python 3.12 and later. Elsewhere (Windows, an Intel Mac) the sdist's build stops with a message; use WSL2 or a Linux container, or set `SVERIFY_BUILD_FROM_SOURCE=1` to build from source, which needs [elan](https://github.com/leanprover/elan) and starts a full `lake build` of every generated Lean module, minutes of work that can load every core. Contributors with a built checker set `SVERIFY_PREBUILT_CHECKER=<path to substrait-check>`, and an editable install links it.


# Container image

[distribution/docker/Dockerfile](https://github.com/AlexanderNenninger/sverify/blob/main/distribution/docker/Dockerfile) builds an image with sverify and the `delta`, `iceberg` and `duckdb` extras. No registry publishes it yet ([\#770](https://github.com/AlexanderNenninger/sverify/issues/770)). [The container image](../ci/image.md) says what is in it, how to build it and how to run `check` in it.


# Nightly builds

Each night, when [main](../reference/cli.main.md#sverify.cli.main) has changed, the [`nightly` pre-release](https://github.com/AlexanderNenninger/sverify/releases/tag/nightly) gets its wheels, versioned `<next minor>.dev<commits>+g<sha>`, so they sort after the latest release. They are not on PyPI:

``` bash
# skip: installs software on the reader's machine
uv add "sverify>=0.8.0.dev0" --find-links https://github.com/AlexanderNenninger/sverify/releases/expanded_assets/nightly
pip install --pre sverify --find-links https://github.com/AlexanderNenninger/sverify/releases/expanded_assets/nightly
```

`uv add` records the version and drops the `--find-links` page, so add the page to your `pyproject.toml`; `uv lock --upgrade-package sverify` then moves to the latest nightly:

``` toml
[tool.uv]
find-links = ["https://github.com/AlexanderNenninger/sverify/releases/expanded_assets/nightly"]
```

Each build's wheels stay on the release for 30 days, so a wheel's own URL pins one build for that long. `--find-links` sees every build on the page and picks the newest. Copy a URL from the release page:

``` bash
# skip: installs software on the reader's machine
pip install "sverify @ https://github.com/AlexanderNenninger/sverify/releases/download/nightly/sverify-<version>-py3-none-<platform>.whl"
```
