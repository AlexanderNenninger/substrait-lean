"""`scripts/ci/docs_no_web_fonts.py` turns off the theme's web font, once."""

import importlib.util
import sys

import pytest

from _repo import ROOT, needs_repo

SCRIPT = ROOT / "python" / "scripts" / "ci" / "docs_no_web_fonts.py"

pytestmark = needs_repo


@pytest.fixture(scope="module")
def script():
    spec = importlib.util.spec_from_file_location("docs_no_web_fonts", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["docs_no_web_fonts"] = module
    spec.loader.exec_module(module)
    return module


THEME = "// theme\n/*-- scss:defaults --*/\n$h2-font-size: 1.5rem;\n\n/*-- scss:rules --*/\n"


def test_the_web_font_is_turned_off_in_the_defaults(script):
    out = script.disable_web_font(THEME)
    assert out == (
        "// theme\n/*-- scss:defaults --*/\n$web-font-path: false;\n"
        "$h2-font-size: 1.5rem;\n\n/*-- scss:rules --*/\n"
    )
    assert script.disable_web_font(out) == out


def test_a_theme_without_defaults_is_refused(script):
    with pytest.raises(ValueError, match="scss:defaults"):
        script.disable_web_font("/*-- scss:rules --*/\n")


def test_great_docs_runs_it_before_rendering():
    yml = (ROOT / "python" / "great-docs.yml").read_text(encoding="utf-8")
    assert "pre_render: scripts/ci/docs_no_web_fonts.py" in yml
