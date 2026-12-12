"""Which of CI's jobs a change can affect: the routing of `ci.yml`'s `changes` job.

Two tables decide it. `AREAS` names groups of paths, each a regular
expression over a path relative to the repository's root. `JOBS` says which
areas each job reads: a job runs when a changed file is in an area it reads,
or, for the jobs `Skips` describes, when a changed file is outside the docs,
the ledgers and the areas it skips.

    git diff --name-only "$BASE"...HEAD | python3 python/scripts/ci/changes.py \
        --event pull_request --base-ref main --head-ref my-branch >> "$GITHUB_OUTPUT"

prints one `name=value` line per output of the `changes` job. With
`--cache-inputs` it prints the changed files that a push to main must build
to keep main's Lean caches warm, and exits 1 when there are none.

`python/tests/test_ci_changes.py` checks the routing. The script reads only
the standard library, so CI runs it with the runner's own Python.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections.abc import Iterable
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]

_SRC = r"python/src/sverify"
_TESTS = r"python/tests"

#: The Lean inputs: every `.lean` file, lakefile, manifest and toolchain of
#: the root package and the packages it requires, so not float-bounds' (the
#: `floats` job's), the regen scripts' under `python/` or the outside engine
#: template's (`outside-engine.yml`). The root's `SubstraitCheckExamples`
#: library lives under `docs/templates/engine/` and is one.
LEAN = (
    r"^(?!(float-bounds|python|docs/templates/engine/outside)/)"
    r"(.*\.lean|(.*/)?(lakefile\.(lean|toml)|lake-manifest\.json|lean-toolchain))$"
)

#: Area name -> the paths in it.
AREAS: dict[str, str] = {
    # `docs/`'s own pages: the folders under it (the notebooks, the templates,
    # the decisions, the upstream records) are areas of their own.
    "docs": r"^(docs/[^/]+$|docs/(theorems|changelog\.d)/|\.claude/|[^/]+\.md$)",
    "ledger": (
        r"^(docs/upstream/|engines/((areas|case-differences|fact\.schema)\.json|README\.md)$"
        r"|engines/[^/]+/(facts|probes|replay)/|python/tests/lift_backlog\.json$)"
    ),
    "backlog": r"^python/tests/lift_backlog\.json$",
    # Under a ledger folder, but read by `duckdb-replay` as its baseline.
    "replay-inputs": r"^engines/duckdb/replay/benchmarks\.json$",
    # The areas only one job, or no job but `test (core)` and `test (duckdb)`,
    # can read.
    "snowflake": rf"^({_SRC}/sql/snowflake\.py$|{_TESTS}/test_sql_snowflake\.py$)",
    # The engine packages (#1189): their Python, tests, facts and probes.
    "spark": rf"^(engines/spark/|{_TESTS}/spark_session\.py$)",
    "polars": r"^(engines/polars/|python/tools/sverify_dev/probe_polars\.py$)",
    "io": rf"^({_SRC}/io/|{_TESTS}/test_io_)",
    "pytests": rf"^{_TESTS}/",
    "tools": r"^python/tools/",
    "notebooks": r"^docs/notebooks/",
    # sverify-dbt, a package of its own.
    "dbt": r"^dbt/",
    # The pipeline template, which only the `template` job reads.
    "template": r"^docs/templates/(pipelines|orchestrators)/",
    "lean": LEAN,
    # The build budget and the checker's speed, which `lean` and `checker` run.
    "lean-checks": (
        r"^(python/scripts/lean/(lean_timings\.py|lean-budget\.json|checker_speed\.py)$"
        r"|tests/checker-speed/)"
    ),
    # What names and keys the Lean caches: a change here starts them afresh.
    "lean-cache": (
        r"^(\.github/actions/(setup-lean|build-checker)/|python/scripts/lean/packages\.py$)"
    ),
    "float-bounds": r"^float-bounds/",
    "float-bounds-build": (
        r"^(core/(lakefile\.toml|lake-manifest\.json)$|lean-toolchain$|\.github/actions/setup-lean/)"
    ),
    "ci": r"^\.github/workflows/ci\.yml$",
    "lock": r"^(uv\.lock|pyproject\.toml)$",
    # What the wheel's tests read differently from the source's: the
    # packaging, the tests (one may read a repository file) and the
    # package's data files.
    "packaging": (
        r"^(\.python-version$|python/(pyproject\.toml|hatch_build\.py"
        r"|scripts/release/wheel_tests\.sh|tests/|tools/)"
        r"|python/src/.*\.(json|proto|md|toml|txt|ya?ml)$"
        r"|engines/[^/]+/(pyproject\.toml$|tests/|src/))"
    ),
    # The `sverify check` action and the pre-commit hook, and the CLI they run.
    "action": r"^(distribution/github-action/|\.pre-commit-hooks\.yaml$|python/src/sverify/cli/)",
    # sverify-dbt reads sverify and what the checker proves; the tour's dbt
    # notebook runs there too.
    "dbt-inputs": r"^(docs/notebooks/08_dbt\.py$|python/|core/|analysis/|engines/)",
    # Both replays call `verify`: any change to the package's own code can
    # move them, its I/O, CLI, skills and schemas cannot.
    "sverify-code": r"^python/src/sverify/(?!(io|cli|skills|schemas)/)",
    "engine-code": r"^engines/[^/]+/src/",
    "evidence-inputs": (
        r"^(python/tools/sverify_dev/(ibis_replay|substrait_validator|spark_replay)\.py$"
        r"|python/tests/(ibis_replay/|substrait_validator\.json$)|engines/spark/replay/)"
    ),
}

_COMPILED = {name: re.compile(pattern) for name, pattern in AREAS.items()}


def area_of(path: str, area: str) -> bool:
    return _COMPILED[area].search(path) is not None


@dataclass(frozen=True)
class Reads:
    """A job that runs when a changed file is in one of `areas` (always in a
    merge batch when `batch`)."""

    areas: tuple[str, ...]
    batch: bool = False


@dataclass(frozen=True)
class Skips:
    """A job that runs when a changed file is outside the docs, the ledgers
    and `areas`, or is one of the replay's inputs."""

    areas: tuple[str, ...]


_UNREAD = ("notebooks", "dbt", "template")

#: Job flag -> the areas it reads. `floats` also reads the core modules
#: float-bounds imports (`float_deps`).
JOBS: dict[str, Reads | Skips] = {
    "proofs": Reads(("lean", "lean-checks")),
    "floats": Reads(("float-bounds", "float-bounds-build", "ci")),
    # `duckdb-replay` runs the lift and DuckDB, no pytest.
    "replay": Skips(("spark", "snowflake", "io", "pytests", *_UNREAD)),
    # The notebooks run sverify, neither tests nor `sverify_dev`.
    "notebooks": Skips(("pytests", "tools", "dbt", "template")),
    # The `test` matrix's engines. Spark reads `io`: `test_io_native_spark.py`
    # runs the scans it builds.
    "polars": Skips(("spark", *_UNREAD)),
    "spark": Skips(("polars", "snowflake", *_UNREAD)),
    "python": Reads(("packaging", "lock", "ci"), batch=True),
    "action": Reads(("action", "ci"), batch=True),
    "dbt": Reads(("dbt", "dbt-inputs", "lean", "lock", "ci")),
    "evidence": Reads(
        ("sverify-code", "engine-code", "evidence-inputs", "lock", "ci", "lean"), batch=True
    ),
    "dbtreplay": Reads(("sverify-code", "engine-code", "dbt", "lock", "ci", "lean"), batch=True),
}

#: The outputs a run outside a pull request sets true, everything else false.
FLAGS = (
    "code",
    "floats",
    "proofs",
    "replay",
    "notebooks",
    "dbt",
    "dbtreplay",
    "evidence",
    "python",
    "action",
)

_IMPORT = re.compile(r"^((public|meta|private) )*import (Sverify\.[A-Za-z0-9_.]+)", re.M)


def float_deps(root: Path = ROOT) -> set[str]:
    """The core and analysis files float-bounds' bridge imports, transitively."""
    todo = [
        m.group(3)
        for f in sorted((root / "float-bounds").rglob("*.lean"))
        for m in _IMPORT.finditer(f.read_text())
    ]
    seen: set[str] = set()
    files: set[str] = set()
    while todo:
        module = todo.pop()
        if module in seen:
            continue
        seen.add(module)
        rel = None
        for package in ("core", "analysis"):
            candidate = f"{package}/{module.replace('.', '/')}.lean"
            if (root / candidate).is_file():
                rel = candidate
        if rel is None:
            continue
        files.add(rel)
        todo += [m.group(3) for m in _IMPORT.finditer((root / rel).read_text())]
    return files


def runs_examples(path: str, root: Path = ROOT) -> bool:
    """A page `test_readme.py` runs: its `ROOT / "docs" / "x.md"` entry, or a
    page of docs/theorems/, which it globs."""
    if path.startswith("docs/theorems/") and path.endswith(".md"):
        return True
    if not path.endswith(".md"):
        return False
    entry = "ROOT / " + " / ".join(f'"{part}"' for part in path.split("/"))
    return entry in (root / "python" / "tests" / "test_readme.py").read_text()


def matrix(backends: Iterable[str], spark: bool) -> str:
    shards = [f'{{"backends":"core","shard":"{i}/3"}}' for i in (1, 2, 3)]
    if spark:
        shards += [f'{{"backends":"spark","shard":"{i}/2"}}' for i in (1, 2)]
    names = ",".join(f'"{b}"' for b in backends)
    return f'{{"backends":[{names}],"include":[{",".join(shards)}]}}'


def runs(job: Reads | Skips, files: list[str], batch: bool) -> bool:
    if isinstance(job, Skips):
        skipped = ("docs", "ledger", *job.areas)
        return any(
            area_of(f, "replay-inputs") or not any(area_of(f, a) for a in skipped) for f in files
        )
    return (job.batch and batch) or any(area_of(f, a) for f in files for a in job.areas)


def pull_request(files: list[str], head_ref: str, root: Path = ROOT) -> dict[str, str]:
    """The outputs for a pull request into main or a release branch."""
    out: dict[str, bool | str] = {"ledger": False, "backlog": False, "upstack": False}
    code = any(
        not (area_of(f, "docs") or area_of(f, "ledger"))
        or runs_examples(f, root)
        or area_of(f, "replay-inputs")
        for f in files
    )
    out["code"] = code
    if not code:
        out["ledger"] = any(area_of(f, "ledger") for f in files)
        out["backlog"] = any(area_of(f, "backlog") for f in files)
    batch = head_ref.startswith("batch/")
    out["batch"] = batch
    flags = {name: runs(job, files, batch) for name, job in JOBS.items()}
    deps = float_deps(root)
    flags["floats"] = flags["floats"] or any(f in deps for f in files)
    backends = ["duckdb"] + (["polars snowflake"] if flags.pop("polars") else [])
    out["matrix"] = matrix(backends, flags.pop("spark"))
    out.update(flags)
    return {k: str(v).lower() if isinstance(v, bool) else v for k, v in out.items()}


def outputs(
    event: str, base_ref: str, head_ref: str, files: list[str], tested: bool = False
) -> dict[str, str]:
    """Every output of the `changes` job. `tested`: a push to main whose tree a
    passing pull request run already tested (the job checks it)."""
    base = {"ledger": "false", "backlog": "false", "upstack": "false"}
    if event != "pull_request":
        if tested:
            return base | dict.fromkeys(FLAGS, "false") | {"matrix": '{"backends":["duckdb"]}'}
        return (
            base
            | dict.fromkeys(FLAGS, "true")
            | {"matrix": matrix(["duckdb", "polars snowflake"], True)}
        )
    if base_ref != "main" and not base_ref.startswith("release/"):
        print(
            f"Base is {base_ref}: static only until the pull request targets main.", file=sys.stderr
        )
        return base | {"code": "false", "floats": "false", "upstack": "true"}
    return pull_request(files, head_ref)


def cache_inputs(files: Iterable[str]) -> list[str]:
    """The changed files a push to main builds for main's Lean caches: the
    Lean inputs, float-bounds' and the caches' own paths and keys."""
    return [f for f in files if any(area_of(f, a) for a in ("lean", "float-bounds", "lean-cache"))]


def main(argv: list[str] | None = None, stdin: Iterable[str] = sys.stdin) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--event", default="pull_request")
    parser.add_argument("--base-ref", default="main")
    parser.add_argument("--head-ref", default="")
    parser.add_argument("--tested", action="store_true", help="the tree was tested (push)")
    parser.add_argument("--cache-inputs", action="store_true", help=cache_inputs.__doc__)
    args = parser.parse_args(argv)
    files = [line.strip() for line in stdin if line.strip()]
    if args.cache_inputs:
        found = cache_inputs(files)
        print("\n".join(found))
        return 0 if found else 1
    for key, value in outputs(args.event, args.base_ref, args.head_ref, files, args.tested).items():
        print(f"{key}={value}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
