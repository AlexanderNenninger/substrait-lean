"""CI's routing (`python/scripts/ci/changes.py`): which jobs a change runs."""

import importlib.util
import json
import re
import sys

import pytest

from _repo import ROOT, needs_repo

pytestmark = needs_repo


@pytest.fixture(scope="module")
def changes():
    path = ROOT / "python" / "scripts" / "ci" / "changes.py"
    spec = importlib.util.spec_from_file_location("ci_changes", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["ci_changes"] = module  # dataclasses look their module up
    spec.loader.exec_module(module)
    return module


def jobs(outputs: dict[str, str]) -> str:
    """The outputs that are true, with the `test` matrix's engines as
    `polars` and `spark`, sorted: what a row of `SINGLE` records."""
    on = {k for k, v in outputs.items() if v == "true"}
    m = json.loads(outputs["matrix"])
    if "polars snowflake" in m["backends"]:
        on.add("polars")
    if any(i["backends"] == "spark" for i in m.get("include", [])):
        on.add("spark")
    return " ".join(sorted(on))


#: A pull request into main that changes one file -> the jobs it runs. One
#: file for each outcome among the repository's files, and the Lean
#: packages' configuration.
SINGLE = [
    (".claude/skills/add-function/SKILL.md", ""),
    (".github/ISSUE_TEMPLATE/audit.yml", "code notebooks polars replay spark"),
    (".github/actions/setup-lean/action.yml", "code floats notebooks polars replay spark"),
    (
        ".github/workflows/ci.yml",
        "action code dbt dbtreplay evidence floats notebooks polars python replay spark",
    ),
    (".pre-commit-hooks.yaml", "action code notebooks polars replay spark"),
    (".python-version", "code notebooks polars python replay spark"),
    ("Main.lean", "code dbt dbtreplay evidence notebooks polars proofs replay spark"),
    ("README.md", "code"),
    (
        "SubstraitLean/ContractCheck.lean",
        "code dbt dbtreplay evidence notebooks polars proofs replay spark",
    ),
    (
        "analysis/Sverify/Analysis/Contracts.lean",
        "code dbt dbtreplay evidence floats notebooks polars proofs replay spark",
    ),
    ("dbt/.gitignore", "code dbt dbtreplay"),
    ("docs/development.md", "code"),
    ("docs/notebooks/01_duplicate_payments.py", "code notebooks"),
    ("docs/notebooks/08_dbt.py", "code dbt notebooks"),
    ("docs/templates/engine/outside/lakefile.lean", "code notebooks polars replay spark"),
    ("docs/theorems/README.md", "code"),
    ("docs/upstream/README.md", "ledger"),
    ("engines/README.md", "dbt ledger"),
    ("engines/duckdb/LICENSE", "code dbt notebooks polars replay spark"),
    ("engines/duckdb/pyproject.toml", "code dbt notebooks polars python replay spark"),
    ("engines/duckdb/replay/benchmarks.json", "code dbt notebooks polars replay spark"),
    (
        "engines/duckdb/src/sverify_duckdb/__init__.py",
        "code dbt dbtreplay evidence notebooks polars python replay spark",
    ),
    ("engines/polars/LICENSE", "code dbt notebooks polars replay"),
    (
        "engines/polars/Sverify/Polars.lean",
        "code dbt dbtreplay evidence notebooks polars proofs replay",
    ),
    (
        "engines/polars/lake-manifest.json",
        "code dbt dbtreplay evidence notebooks polars proofs replay",
    ),
    ("engines/polars/pyproject.toml", "code dbt notebooks polars python replay"),
    (
        "engines/polars/src/sverify_polars/__init__.py",
        "code dbt dbtreplay evidence notebooks polars python replay",
    ),
    ("engines/spark/LICENSE", "code dbt notebooks spark"),
    ("engines/spark/Sverify/Spark.lean", "code dbt dbtreplay evidence notebooks proofs spark"),
    ("engines/spark/pyproject.toml", "code dbt notebooks python spark"),
    ("engines/spark/replay/LICENSE-spark", "dbt evidence ledger"),
    (
        "engines/spark/src/sverify_spark/__init__.py",
        "code dbt dbtreplay evidence notebooks python spark",
    ),
    (
        "engines/substrait/lakefile.toml",
        "code dbt dbtreplay evidence notebooks polars proofs replay spark",
    ),
    ("float-bounds/FloatBounds.lean", "code floats notebooks polars replay spark"),
    ("float-bounds/lakefile.toml", "code floats notebooks polars replay spark"),
    (
        "frontend/Sverify/Frontend.lean",
        "code dbt dbtreplay evidence notebooks polars proofs replay spark",
    ),
    (
        "frontend/lake-manifest.json",
        "code dbt dbtreplay evidence notebooks polars proofs replay spark",
    ),
    ("frontend/lakefile.toml", "code dbt dbtreplay evidence notebooks polars proofs replay spark"),
    ("lean-toolchain", "code dbt dbtreplay evidence floats notebooks polars proofs replay spark"),
    ("python/scripts/lean/RegenLift.lean", "code dbt notebooks polars replay spark"),
    ("python/scripts/lean/checker_speed.py", "code dbt notebooks polars proofs replay spark"),
    ("python/src/sverify/__init__.py", "code dbt dbtreplay evidence notebooks polars replay spark"),
    ("python/src/sverify/cli/__init__.py", "action code dbt notebooks polars replay spark"),
    ("python/src/sverify/io/__init__.py", "code dbt notebooks polars spark"),
    ("python/src/sverify/sql/snowflake.py", "code dbt dbtreplay evidence notebooks polars"),
    ("python/tests/_arrow_store.py", "code dbt polars python spark"),
    ("python/tests/ibis_replay/LICENSE-ibis", "code dbt evidence polars python spark"),
    ("python/tests/lift_backlog.json", "backlog dbt ledger python"),
    ("python/tests/spark_session.py", "code dbt python spark"),
    ("python/tests/test_sql_snowflake.py", "code dbt polars python"),
    ("python/tools/sverify_dev/__init__.py", "code dbt polars python replay spark"),
    ("python/tools/sverify_dev/ibis_replay.py", "code dbt evidence polars python replay spark"),
    ("python/tools/sverify_dev/probe_polars.py", "code dbt polars python replay"),
    ("tests/checker-speed/requests.jsonl.gz", "code notebooks polars proofs replay spark"),
]


@pytest.mark.parametrize(("path", "expected"), SINGLE)
def test_one_file(changes, path, expected):
    assert (ROOT / path).exists(), path
    assert jobs(changes.outputs("pull_request", "main", "feature", [path])) == expected


def test_docs_and_ledgers_run_no_code(changes):
    files = ["docs/upstream/README.md", "engines/README.md", "python/tests/lift_backlog.json"]
    out = changes.outputs("pull_request", "main", "feature", files)
    assert out["code"] == "false"
    assert out["ledger"] == out["backlog"] == "true"


def test_a_page_the_readme_test_runs_is_code(changes):
    assert changes.runs_examples("docs/theorems/README.md")
    assert changes.runs_examples("docs/development.md")
    assert not changes.runs_examples("docs/comparison.md")


def test_a_merge_batch_runs_every_gate(changes):
    out = changes.outputs("pull_request", "main", "batch/1211", ["README.md"])
    assert jobs(out) == "action batch code dbtreplay evidence python"


def test_a_stacked_pull_request_runs_static_only(changes):
    out = changes.outputs("pull_request", "claude/base", "feature", ["python/src/sverify/api.py"])
    assert out == {
        "ledger": "false",
        "backlog": "false",
        "upstack": "true",
        "code": "false",
        "floats": "false",
    }


def test_main_runs_everything_unless_tested(changes):
    out = changes.outputs("push", "", "", [])
    assert set(changes.FLAGS) <= {k for k, v in out.items() if v == "true"}
    assert jobs(out).endswith("polars proofs python replay spark")
    tested = changes.outputs("push", "", "", [], tested=True)
    assert jobs(tested) == ""
    assert tested["matrix"] == '{"backends":["duckdb"]}'


def test_float_bounds_reads_the_core_it_imports(changes):
    deps = changes.float_deps()
    assert deps and all(d.startswith(("core/", "analysis/")) for d in deps)


def test_cli_prints_outputs(changes, capsys):
    assert changes.main(["--head-ref", "feature"], ["README.md\n"]) == 0
    printed = dict(line.split("=", 1) for line in capsys.readouterr().out.splitlines())
    assert jobs(printed) == "code"
    assert changes.main(["--cache-inputs"], ["README.md\n"]) == 1
    assert changes.main(["--cache-inputs"], ["core/lakefile.toml\n"]) == 0


@pytest.mark.parametrize(
    "files",
    [
        ["float-bounds/FloatBounds.lean", "float-bounds/lakefile.toml"],
        ["python/scripts/lean/RegenLift.lean"],
        ["docs/templates/engine/outside/lakefile.lean"],
    ],
)
def test_lean_inputs_leave_out_float_bounds_python_and_docs(changes, files):
    assert changes.outputs("pull_request", "main", "feature", files)["proofs"] == "false"


def test_the_root_libraries_src_dirs_are_lean_inputs(changes):
    """A library of the root package with a `srcDir` of its own (the engine
    template's examples) is built by `lean`."""
    lakefile = (ROOT / "lakefile.lean").read_text(encoding="utf-8")
    libs = re.findall(r'lean_lib (\w+) where\s+srcDir := "([^"]+)"', lakefile)
    assert libs
    for name, src_dir in libs:
        sources = sorted((ROOT / src_dir / name).rglob("*.lean"))
        assert sources, name
        for f in sources:
            path = f.relative_to(ROOT).as_posix()
            assert changes.outputs("pull_request", "main", "feature", [path])["proofs"] == "true"


@pytest.mark.parametrize(
    "path",
    [
        "frontend/lakefile.toml",
        "frontend/lake-manifest.json",
        "engines/substrait/lakefile.toml",
        "engines/duckdb/lake-manifest.json",
        "engines/spark/lean-toolchain",
    ],
)
def test_every_package_configuration_is_a_lean_input(changes, path):
    assert changes.outputs("pull_request", "main", "feature", [path])["proofs"] == "true"


@pytest.mark.parametrize(
    "path",
    [
        ".github/actions/setup-lean/action.yml",
        ".github/actions/build-checker/action.yml",
        "python/scripts/lean/packages.py",
    ],
)
def test_a_new_cache_definition_warms_main_caches(changes, path):
    """A changed cache path or key starts the cache afresh, so main's push must build it."""
    assert changes.cache_inputs([path]) == [path]


def test_float_bounds_still_warms_main_caches(changes):
    assert changes.cache_inputs(["float-bounds/FloatBounds.lean", "README.md"]) == [
        "float-bounds/FloatBounds.lean"
    ]


@pytest.mark.parametrize("path", ["frontend/Sverify/Frontend/Parse.lean", "Main.lean"])
def test_dbt_reads_every_lean_input(changes, path):
    assert changes.outputs("pull_request", "main", "feature", [path])["dbt"] == "true"
