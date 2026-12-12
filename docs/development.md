# Developing sverify

A contributor with a clone sets it up, edits Lean or Python, checks the
change where it is cheap and opens a pull request that CI tests in full.
The [README's Development section](../README.md#development) installs the
tools; this guide picks up from there.

## Tasks

Every developer command is a [poe](https://poethepoet.natn.io) task in the
root [`pyproject.toml`](../pyproject.toml), which holds nothing else. Run
`poe` alone to list them with their help, and `poe <task>` from anywhere in
the repository:

```bash
# skip: builds or tests the repository, which needs elan and takes minutes
.venv/bin/poe doctor             # elan and Lean, uv and .venv, Java, the checker
```

The root is also a uv workspace: `python/`, `engines/duckdb`,
`engines/polars`, `engines/spark`, `engines/fabric` and `dbt/` share one
`uv.lock` and one `.venv`, and each depends on the others as workspace
members. `uv sync` at the root installs all six with their dev tools. `uv sync --project python`
installs sverify and its dev group only, and removes the rest, as most CI
jobs do; a `uv run` in `python/` adds what sverify needs and removes nothing.

Each task runs in `.venv` and names the directory it runs in. A task never
goes through `uv run`: after a change to a `pyproject.toml` or `uv.lock`,
`uv run` rebuilds sverify, and its build hook starts a full `lake build`.
`poe` from python/ finds the same tasks.

Names are verb-object, grouped by their first word:

| Group | Tasks | Cost | Where |
|---|---|---|---|
| `check-*` | `check-proofs`, `check-float-bounds`, `check-facts`, `check-decisions`, `check-bugs`, `check-ulp` | Proofs: a full `lake build`, about four minutes cold ([build-performance.md](build-performance.md)); the ledgers: seconds | `check-proofs` in CI, or on a GitHub runner (`regen.yml`, task `check-proofs`) or homelab, never on the laptop; the ledgers on the laptop |
| `build-*` | `build-checker` | An incremental `lake build substrait-check` | Laptop, two slots |
| `test*` | `test`, `test-all`, `test-cov`, `test-core`, `test-duckdb`, `test-polars`, `test-snowflake`, `test-spark`, `test-golden`, `test-notebooks`, `test-wheel`, `test-chaos` | `test`: the fast set on 2 workers; `test-all` takes every core with full Hypothesis counts | `test` and `test-golden` on the laptop; the rest in CI, `test-chaos` on homelab |
| `lint`, `fmt`, `typecheck` | ruff and pyrefly over python/, the notebooks and the engine packages | Seconds | Laptop, before every push |
| `regen-*` | `regen-lowering`, `regen-lift`, `regen-trusted-base`, `regen-tables` | The lowering and lift searches cap Lean at 8 GB | `regen-lowering` and `regen-lift` on a GitHub runner ([Generated files](#generated-files)) or on homelab (`homelab-run --detach`), whichever is free; `regen-trusted-base` and `regen-tables` on homelab |
| `bench*` | `bench NAME`, `bench-lean`, `bench-checker`, `bench-memory` | Minutes to hours | Homelab, `--exclusive` |
| `replay-*`, `fuzz-*` | `replay-duckdb`, `replay-polars`, `replay-spark`, `replay-ibis`, `replay-substrait`, `fuzz-queries`, `fuzz-duckdb` | Many checker calls, whose memory grows past the laptop's | CI or homelab; the ledgers' re-recordings also on a GitHub runner ([Generated files](#generated-files)) |
| `docs-*` | `docs-pages`, `docs-build`, `docs-build-versions`, `docs-preview` | Needs [Quarto](https://quarto.org) and `uv sync --group docs` | Laptop |
| `release-*` | `release-set-version`, `release-pin-links`, `release-notebooks`, `release-wheel-notebooks`, `release-check-packages`, `release-check-wheel` | Seconds | The release branch ([the release skill](../.claude/skills/release-sverify/SKILL.md)) |
| `doctor`, `report-*` | `doctor` checks the setup (elan and Lean, uv and `.venv`, Java, the checker); `report-coverage` summarises `test-cov`'s report as CI does | Seconds | Laptop |
| `start-*`, `stop-*` | `start-marquez`, `stop-marquez`: a Marquez server for the OpenLineage tests | Needs podman or Docker | Laptop |
| `qa` | `check-proofs`, `build-checker`, `lint`, `typecheck`, `test-golden`, `test-all`, `test-notebooks` in order | All of the above | Homelab (`qa-homelab BRANCH`) or CI |

The laptop has two slots and homelab three. The drivers in
`~/Projects/agentic-tools/drivers` take them (`local-run`, `lean-check`,
`homelab-run`, `homelab-qa`), and [CLAUDE.md](../CLAUDE.md#check-capacity-before-expensive-tasks)
holds the rules.

## The edit, check and test loop

1. Edit. A Lean change builds with `lake build` (or `lean-check FILE` for one
   module); a Python change needs no build.
2. Check what you touched: `poe test` for Python, or a narrower
   `pytest tests/test_x.py` from python/; `lake build --wfail` for Lean.
3. Before the push: `poe fmt`, `poe lint` and `poe typecheck`, which CI's
   `static` job runs.
4. Push once, with the work finished. CI runs everything the change can
   affect.

## Where things live

The [README's table](../README.md#how-the-parts-fit) maps the source
directories. For development:

| Path | Contents |
|---|---|
| `pyproject.toml`, `uv.lock` | The uv workspace and its one lock; the poe tasks, and the directories they read in `[tool.poe.env]` |
| `python/scripts/bench/` | The benchmarks (`poe bench NAME`) |
| `python/scripts/lean/` | The lowering and lift regenerations, the Lean build budget (`lean-budget.json`, `lean_timings.py`) and the checker's speed guard |
| `python/scripts/release/` | The version bump, the PyPI page's links, the notebooks' headers and the wheel checks |
| `python/scripts/ci/` | `poe doctor`, homelab's QA script, the docs site's pages, the coverage summary and the other CI helpers |
| `python/tools/sverify_dev/` | The development package: coverage, catalogue, replays, fuzzers, the ledger checkers |
| `.github/workflows/` | CI (`ci.yml`), the wheels, the docs site, the generated tables |
| `.claude/skills/` | The task recipes the agents follow, linked below |
| `docs/decisions/` | One JSON document per decision; [ledger.md](ledger.md) lists them |

## How CI picks jobs

On a pull request, the `changes` job of [ci.yml](../.github/workflows/ci.yml)
runs the jobs the changed files can affect; a merge batch (`batch/*`), main
and the release branches run everything. A pull request that changes only
docs runs `static`, unless a page's examples run in `tests/test_readme.py`;
one that changes only the ledgers (facts, probes,
`docs/upstream/`) runs `static` and `ledger`, and one into a branch other
than main or a release branch (a stack) runs `static` only. The header of
`ci.yml` says which job reads what. The rules come from the tables of
[changes.py](../python/scripts/ci/changes.py), and
[test_ci_changes.py](../python/tests/test_ci_changes.py) tests them. To see
the jobs a pull request from your branch runs:

```bash
poe ci-changes
```

It reads the branch's commits against `origin/main` and prints the `changes`
job's outputs, one `name=value` a line: `proofs=true` when a Lean input
changed, `code=false` when the commits change only docs.

GitHub runs at most 40 jobs at once for the repository, and a full run is
about 25, so a second run already waits for slots. Merge main into a
branch only when it conflicts.

## Generated files

The `Generated files` workflow rewrites these on main after every merge, so a
feature branch never commits them (`poe regen-tables` writes them locally):
the coverage table in [coverage.md](coverage.md), the catalogue's stats
tables, [realizability.md](realizability.md), `docs/upstream/REPORT.md`,
[ledger.md](ledger.md) and the replay summaries of DuckDB, Polars and Spark.

The generated Lean modules (the DuckDB, Polars and Spark lowerings, and the
lifts from DuckDB and Spark SQL) are committed, and a build only checks them.
When a build fails there, `poe regen-lowering` or `poe regen-lift` writes
them again. A local `lake build` takes their proofs as given;
`poe check-proofs`, CI and the wheels check them
([proofs.md, Generated modules](proofs.md#generated-modules)).

The `Regenerate` workflow
([`regen.yml`](../.github/workflows/regen.yml)) runs the jobs that write
files back into a branch on a GitHub runner, for a pushed branch:

```bash
# skip: starts a workflow run on GitHub
gh workflow run regen.yml -f branch=claude/my-branch -f task=regen-lift
gh run list --workflow regen.yml --json databaseId,displayTitle \
  --jq '.[] | select(.displayTitle == "regen-lift on claude/my-branch") | .databaseId'
```

| `task` | Runs |
|---|---|
| `regen-lowering`, `regen-lift` | The poe task of that name |
| `check-proofs` | The full checked build, `lake -R -Kcheck_generated=true build --wfail`; it writes nothing |
| `spark-ledgers` | `poe replay-spark --write`, then `poe replay-spark --engine --write` on Spark |
| `polars-ledgers` | `python -m sverify_dev.polars_tests --write` |
| `duckdb-ledgers` | `python -m sverify_dev.slt` |

`-f args=…` passes files, modules or areas to a ledger task; without it the
task re-records everything. Each run is named after its task and branch, so
`gh run watch` takes the id the second command prints. The run commits what
changed to the branch in one commit, with `git diff --stat` in the run's
summary, and pushes nothing when nothing changed. It leaves out the facts
READMEs' tables the `Generated files` workflow writes. It refuses main,
`release/*`, `published` and `docs-versions`, and one branch runs one task at a time.

The push uses a GitHub App's token, so the pull request's CI starts on it.
The App's client id and private key are the repository secrets
`REGEN_APP_CLIENT_ID` and `REGEN_APP_PRIVATE_KEY`, and the App needs write
access to contents. Without them the run pushes with `GITHUB_TOKEN`, which
starts no CI, and warns: the checks then run on your next push.

Homelab runs the same jobs (`homelab-run --detach`); pick whichever is free.
Benchmarks, probes, long fuzzing, checker runs and anything that reads
private evidence (Snowflake, Fabric) stay on homelab.

## Lean rules

- No `native_decide` and no `sorry`; `decide` only on small terms.
- `#print axioms` of a changed theorem stays as it was, or the pull request
  says why.
- A theorem is never weakened to pass. A false statement is reported with
  the corrected one, its side condition named as a predicate.
- The reference semantics (`Rel.eval`, `Rel.Allowed`) changes only through a
  recorded decision ([decisions.md](decisions.md)).
- Where the reference leaves a choice open, prove membership in `Allowed`.
- CI builds with `--wfail`, so a warning fails it. A new module gets its line
  in [proofs.md](proofs.md).

[core-semantics.md](core-semantics.md) says what belongs in the core and what
in a profile, and [the prove-lean skill](../.claude/skills/prove-lean/SKILL.md)
has the workflow.

## Adding a function, a fact or an engine

- A function, a coverage case or a lift rule: [the add-function skill](../.claude/skills/add-function/SKILL.md).
- An engine's behaviour, probed or read: [the engine-fact skill](../.claude/skills/engine-fact/SKILL.md),
  and [engines/README.md](../engines/README.md) for how facts are judged.
- A workaround for another project's bug: [the upstream-bug skill](../.claude/skills/upstream-bug/SKILL.md).
- An engine: a package in `engines/<engine>/` with its profile, facts and
  lowering ([engine-profiles.md](engine-profiles.md)), and its tests as a
  `test-<engine>` task.

## Wheels

`uv build python --wheel` builds a wheel for the current platform. It bundles a
stripped `substrait-check`, so installing it needs neither Lean nor elan. The
[Wheels workflow](../.github/workflows/wheels.yml) builds and tests wheels for Linux
(x86_64, aarch64) and macOS (arm64). A `v*` tag that matches the
version in `python/pyproject.toml` also publishes them to PyPI. Each night,
when `main` has changed, it publishes them as the
[`nightly` pre-release](https://github.com/AlexanderNenninger/sverify/releases/tag/nightly)
([python/README.md](../python/README.md) shows how to install them). Start one by
hand on `main` with `gh workflow run wheels.yml -f nightly=nightly`.

`uv build python` also builds the sdist. It carries the Lean project under
`lean/`, and `uv build` makes the wheel from it, so the sdist is checked on
every build. Installing from the sdist (on a platform without a wheel) needs
elan; the build hook runs `lake build` there.

To run your own scripts with the package available, from the project root:

```bash
# skip: runs the reader's pipeline
uv run --project python python my_pipeline.py
```

## The docs site

`poe docs-build` builds the docs site of the current tree with
[Great Docs](https://posit-dev.github.io/great-docs/) into
`python/great-docs/_site`. The [Docs workflow](../.github/workflows/docs.yml)
builds the published site, which has a version per minor release (its newest
patch) and one for `main`, "dev", with the latest release at the root and a
selector in the navbar. `python/scripts/ci/docs_versions.py` builds each
version from its own tag, with the brand of the current tree, and puts the
versions together (`poe docs-build-versions` runs it locally). Great Docs
would build every version from the current tree
([GD-1](upstream/bugs/GD-1.json)).

The built versions are kept on the `docs-versions` branch, so a run builds
only what the branch lacks: "dev" on a pull request or a push to `main`, the
new release on a `v*` tag. Only the workflow's deploy job writes the branch,
one commit per deploy (a tag, or a run started by hand), and never
force-pushes it. Never edit it by hand. A run started by hand with
`rebuild: true` builds every version again, for a change to the brand or to
the build itself:

```bash
# skip: starts a workflow run on GitHub
gh workflow run docs.yml -f rebuild=true
```

## Troubleshooting

- `poe: command not found`: call `.venv/bin/poe`, or install poe with
  `uv tool install poethepoet`.
- `lake: command not found`: open a new terminal, or call `~/.elan/bin/lake`.
- `no configuration file …lakefile`: run `lake` from the project root, where
  `lakefile.lean` is.
- `… does not exist` for a notebook or `--project` path: those paths are
  relative to the project root, and `python/` is not the root.
- `poe doctor` says the checker is older than a Lean file: `poe build-checker`.
