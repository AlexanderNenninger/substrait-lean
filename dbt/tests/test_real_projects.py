"""The dbt-real workflow offers the projects `dbt/scripts/real_projects.py`
defines (#177)."""

from __future__ import annotations

import ast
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
