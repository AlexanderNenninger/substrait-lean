"""`scripts/release/set_version.py` and the places that carry sverify's version (#1606)."""

from __future__ import annotations

import importlib.util
import re
import shutil
from pathlib import Path

import pytest

from _repo import needs_repo

REPO = Path(__file__).resolve().parents[2]
SCRIPT = REPO / "python" / "scripts" / "release" / "set_version.py"


def _script():
    spec = importlib.util.spec_from_file_location("set_version", SCRIPT)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _versions(root: Path) -> set[str]:
    """Every version string and `sverify…==` pin of the packages' pyprojects."""
    found = set()
    for name in _script().PINS:
        text = (root / name).read_text()
        own = re.search(r'(?m)^version = "([^"]*)"', text)
        assert own is not None
        found.add(own[1])
        found |= set(re.findall(r'"sverify(?:-\w+)?(?:\[\w+\])?==([^"]*)"', text))
    return found


@needs_repo
def test_the_packages_carry_one_version():
    assert len(_versions(REPO)) == 1


@needs_repo
@pytest.mark.parametrize("version", ["0.9.0", "0.10.0.dev0", "1.0.0rc1"])
def test_set_version_moves_every_place_at_once(tmp_path, version):
    mod = _script()
    for name in mod.PINS:
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPO / name, tmp_path / name)
    mod.set_version(version, tmp_path)
    assert _versions(tmp_path) == {version}


@needs_repo
@pytest.mark.parametrize("engine", ["polars", "spark"])
def test_set_version_moves_the_duckdb_pin_of_an_engine(tmp_path, engine):
    """Polars's and Spark's `run` extras pin `sverify-duckdb[run]` (ruling 403,
    C-3): the bump moves it with their `sverify` pin."""
    mod = _script()
    name = f"engines/{engine}/pyproject.toml"
    (tmp_path / name).parent.mkdir(parents=True)
    shutil.copy(REPO / name, tmp_path / name)
    text = mod.rewrite((tmp_path / name).read_text(), "9.9.9", mod.PINS[name])
    assert '"sverify-duckdb[run]==9.9.9"' in text
    assert '"sverify==9.9.9"' in text


@needs_repo
def test_set_version_refuses_what_is_no_version(tmp_path):
    with pytest.raises(SystemExit):
        _script().set_version("main", tmp_path)


@needs_repo
def test_a_missing_version_line_raises_even_under_python_O():
    with pytest.raises(ValueError, match="no version line"):
        _script().rewrite("name = 'x'\n", "1.0.0", [])


@needs_repo
def test_check_passes_on_the_repository():
    assert _script().check() == []


@needs_repo
def test_a_nightly_version_is_set_and_checked(tmp_path):
    """The Wheels workflow's nightly: a dev release with a local part."""
    mod = _script()
    for name in mod.PINS:
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPO / name, tmp_path / name)
    nightly = "0.12.0.dev4321+gabc1234"
    assert mod.check(nightly, tmp_path)
    mod.set_version(nightly, tmp_path)
    assert mod.check(nightly, tmp_path) == []
    assert _versions(tmp_path) == {nightly}


@needs_repo
def test_check_names_a_pin_left_behind(tmp_path):
    mod = _script()
    for name in mod.PINS:
        (tmp_path / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy(REPO / name, tmp_path / name)
    mod.set_version("1.0.0", tmp_path)
    dbt = tmp_path / "dbt" / "pyproject.toml"
    dbt.write_text(dbt.read_text().replace('"sverify==1.0.0"', '"sverify==0.9.0"'))
    assert mod.check(root=tmp_path) == ["dbt/pyproject.toml: 0.9.0 where 1.0.0 was expected"]
