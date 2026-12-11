"""`docs/development.md` against the root `pyproject.toml`: its task table names every
poe task, and its table of the tables main keeps is `regen-tables`, command for
command (#3385)."""

import re
import tomllib

from _repo import ROOT, needs_repo

pytestmark = needs_repo

DOC = ROOT / "docs" / "development.md"


def _poe() -> dict:
    return tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))["tool"]["poe"]


def _section(heading: str) -> str:
    """The text under `heading` up to the next heading of the same or a higher level,
    without its code blocks (whose comments start with `#`)."""
    text = re.sub(r"^```.*?^```$", "", DOC.read_text(encoding="utf-8"), flags=re.M | re.S)
    level = heading.split(" ", 1)[0]
    start = text.index(f"\n{heading}\n")
    end = re.search(rf"\n#{{1,{len(level)}}} ", text[start + 1 :])
    return text[start : start + 1 + end.start()] if end else text[start:]


def _tasks() -> dict[str, dict]:
    """Every poe task by name, from `[tool.poe.tasks]` and each group's."""
    poe = _poe()
    tasks = dict(poe.get("tasks", {}))
    for group in poe.get("groups", {}).values():
        tasks.update(group.get("tasks", {}))
    return {name: task for name, task in tasks.items() if not name.startswith("_")}


def test_the_task_table_names_every_task():
    named = set(re.findall(r"`([a-z][a-z0-9-]*)(?: [A-Z]+)?`", _section("## Tasks")))
    assert set(_tasks()) - named == set()


def test_the_tables_main_keeps_are_regen_tables():
    regen = _tasks()["regen-tables"]["sequence"]
    rows = re.findall(
        r"^\|[^|]+\| `(python -m sverify_dev\.[^`]+)` \|$", _section("### Tables main keeps"), re.M
    )
    assert rows == regen
