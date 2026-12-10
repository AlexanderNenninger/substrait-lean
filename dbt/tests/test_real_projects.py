"""The dbt-real workflow offers the projects `dbt/scripts/real_projects.py`
defines (#177)."""

from __future__ import annotations

import ast
import importlib.util
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[2]


def test_the_workflows_choice_is_the_scripts_projects() -> None:
    tree = ast.parse((ROOT / "dbt/scripts/real_projects.py").read_text(encoding="utf-8"))
    [projects] = [
        n.value
        for n in tree.body
        if isinstance(n, ast.AnnAssign) and getattr(n.target, "id", "") == "PROJECTS"
    ]
    assert isinstance(projects, ast.Dict)
    names = {k.value for k in projects.keys if isinstance(k, ast.Constant)}
    workflow = yaml.safe_load((ROOT / ".github/workflows/dbt-real.yml").read_text(encoding="utf-8"))
    # YAML reads the key `on` as True.
    choice = workflow[True]["workflow_dispatch"]["inputs"]["project"]["options"]
    assert set(choice) == names | {"all"}


def test_a_seeds_project_loads_its_seeds_before_the_build(monkeypatch, tmp_path) -> None:
    """`dbt build` has no edge from a source to the seed that fills it, so the
    seeds load first and the build leaves them out (#3192)."""
    spec = importlib.util.spec_from_file_location(
        "real_projects", ROOT / "dbt/scripts/real_projects.py"
    )
    assert spec and spec.loader
    rp = importlib.util.module_from_spec(spec)
    # Its dataclasses look the module up by name.
    monkeypatch.setitem(sys.modules, "real_projects", rp)
    spec.loader.exec_module(rp)
    calls: list[tuple[str, ...]] = []
    monkeypatch.setattr(rp, "_dbt", lambda project, *args, **kw: calls.append(args) or "")
    monkeypatch.setattr(rp, "_model_databases", lambda project: None)
    monkeypatch.setattr(rp, "_step", lambda name, started: None)
    record: dict = {}
    rp.build(tmp_path, rp.PROJECTS["hubspot"], [], record, [0.0])
    assert [c[0] for c in calls[:2]] == ["seed", "build"]
    assert calls[1][1:3] == ("--exclude", "resource_type:seed")
    assert "seed" in record
