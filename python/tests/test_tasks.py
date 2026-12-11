"""The developer tasks in the root pyproject.toml (docs/development.md): each
has help text, runs in a directory that exists, and every script in
`python/scripts` is reachable through one."""

import re
import tomllib

import pytest

from _repo import ROOT, needs_repo

pytestmark = needs_repo

SCRIPTS = ROOT / "python" / "scripts"


@pytest.fixture(scope="module")
def poe():
    return tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["poe"]


@pytest.fixture(scope="module")
def tasks(poe):
    """Every task, by name, from the groups `poe` lists them under."""
    found = dict(poe.get("tasks", {}))
    for group in poe["groups"].values():
        assert group.get("heading")
        found.update(group["tasks"])
    return found


def test_root_is_a_virtual_workspace():
    """No `[project]`: each package's metadata stays in its own pyproject.toml,
    and every member's `pyproject.toml` exists."""
    config = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    assert set(config) == {"tool"}
    assert set(config["tool"]) == {"poe", "uv"}
    for member in config["tool"]["uv"]["workspace"]["members"]:
        assert (ROOT / member / "pyproject.toml").is_file()


def test_tasks_have_help_and_directories(poe, tasks):
    env = {"POE_ROOT": str(ROOT), **poe.get("env", {})}

    def expand(text):
        return re.sub(r"\$\{(\w+)\}", lambda m: env[m.group(1)], text)

    for name, task in tasks.items():
        assert task.get("help"), f"{name} has no help"
        assert re.fullmatch(r"[a-z]+(-[a-z0-9]+)*", name), f"{name} is not verb-object"
        cwd = expand(task.get("cwd", "."))
        assert (ROOT / cwd).is_dir(), f"{name} runs in {cwd}, which is missing"


def test_ci_checks_the_proofs_as_poe_does(tasks):
    """CI's `lean` job and `poe check-proofs` build the same targets with the
    same options, so a local check fails where CI would."""
    ci = (ROOT / ".github" / "workflows" / "ci.yml").read_text(encoding="utf-8")
    assert f"- run: {tasks['check-proofs']['cmd']}\n" in ci


def test_qa_runs_tasks_that_exist(tasks):
    assert set(tasks["qa"]["sequence"]) <= set(tasks)


def test_every_script_has_a_task():
    text = (ROOT / "pyproject.toml").read_text(encoding="utf-8")
    for path in sorted(SCRIPTS.glob("*/*")):
        if not path.is_file() or path.suffix == ".json" or path.parent.name == "bench":
            continue  # lean-budget.json is data; `poe bench NAME` runs bench/
        assert f"{path.parent.name}/{path.name}" in text, f"no task runs {path}"
    assert "scripts/bench/bench_${name}.py" in text
