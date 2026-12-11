"""`scripts/ci/docs_versions.py` puts each version's docs together under one selector (#2605)."""

import html
import importlib.util
import json
import re
import sys

import pytest

from _repo import ROOT, needs_repo

SCRIPT = ROOT / "python" / "scripts" / "ci" / "docs_versions.py"

pytestmark = needs_repo


@pytest.fixture(scope="module")
def dv():
    spec = importlib.util.spec_from_file_location("docs_versions", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["docs_versions"] = module
    spec.loader.exec_module(module)
    return module


def _map(text: str) -> dict:
    m = re.search(r"""<meta name="gd-version-map" content=(?:"([^"]*)"|'([^']*)')>""", text)
    assert m
    return json.loads(html.unescape(m.group(1) or m.group(2)))


def test_releases_newest_patch_per_minor(dv):
    tags = ["v0.8.3", "v0.9.0", "v0.10.0", "v0.10.1", "v0.10.1rc1", "nightly", "v1.0.0"]
    got = [r.ref for r in dv.releases(tags, first=(0, 9))]
    assert got == ["v1.0.0", "v0.10.1", "v0.9.0"]
    assert dv.releases(tags, first=(0, 9))[1].tag == "0.10"


def test_versions_config_and_slots(dv):
    rels = dv.releases(["v0.9.0", "v0.10.1"])
    config = dv.versions_config(rels)
    assert config == [
        {"tag": "dev", "label": "dev", "prerelease": True},
        {"tag": "0.10", "label": "0.10.1", "latest": True},
        {"tag": "0.9", "label": "0.9.0"},
    ]
    assert [dv.slot(rels, v["tag"]) for v in config] == ["v/dev", "latest", "v/0.9"]


def _page(version: str) -> str:
    meta = '<meta name="gd-version-map" content="{&quot;versions&quot;:[],&quot;pages&quot;:{}}">'
    return f"<html><head>{meta}</head><body>{version}</body></html>"


def test_assemble_rewrites_every_page(dv, tmp_path):
    rels = dv.releases(["v0.9.0", "v0.10.1"])
    config = dv.versions_config(rels)
    store = tmp_path / "store"
    for slot, files in {
        "latest": ["index.html", "reference/index.html", "reference/Contract.html"],
        "v/0.9": ["index.html", "reference/index.html"],
        "v/dev": ["index.html", "reference/index.html", "reference/Contract.html", "new.html"],
    }.items():
        for f in files:
            (store / slot / f).parent.mkdir(parents=True, exist_ok=True)
            (store / slot / f).write_text(_page(slot), encoding="utf-8")
    # A version built by Great Docs also holds its own alias folders, which are dropped.
    (store / "latest" / "v" / "latest").mkdir(parents=True)
    (store / "latest" / "v" / "latest" / "index.html").write_text("absolute", encoding="utf-8")

    out = tmp_path / "site"
    assert dv.assemble(store, out, config, rels) == 9
    # The schemas are served once, at the site's root (#3330).
    assert (out / "schemas" / "refresh" / "2.json").is_file()
    assert not list((out / "v").rglob("schemas"))

    manifest = _map((out / "v" / "0.9" / "index.html").read_text(encoding="utf-8"))
    assert manifest == json.loads((out / "_version_map.json").read_text(encoding="utf-8"))
    assert [(v["tag"], v["path_prefix"]) for v in manifest["versions"]] == [
        ("dev", "v/dev"),
        ("0.10", ""),
        ("0.9", "v/0.9"),
    ]
    pages = manifest["pages"]
    assert pages["reference/Contract.html"] == ["dev", "0.10"]
    assert pages["reference/"] == pages["reference/index.html"] == ["dev", "0.10", "0.9"]
    assert pages[""] == ["dev", "0.10", "0.9"]
    assert pages["new.html"] == ["dev"]
    assert (
        (out / "reference" / "Contract.html")
        .read_text(encoding="utf-8")
        .endswith("latest</body></html>")
    )
    assert "url=../../" in (out / "v" / "latest" / "index.html").read_text(encoding="utf-8")
    assert not (out / "v" / "0.9" / "v").exists()


def test_rewrite_quotes_the_map_once(dv):
    manifest = {"versions": [{"tag": "dev", "label": "it's <dev> & co"}], "pages": {}}
    page = dv.rewrite_version_map(_page("dev"), manifest)
    assert _map(page) == manifest
    assert _map(dv.rewrite_version_map(page, {"versions": [], "pages": {}})) == {
        "versions": [],
        "pages": {},
    }


def test_rewrite_leaves_pages_without_a_map(dv):
    text = "<html><head></head></html>"
    assert dv.rewrite_version_map(text, {"versions": [], "pages": {}}) == text


def test_prepare_lays_the_brand_over_an_old_tree(dv, tmp_path):
    yaml = pytest.importorskip("yaml")
    py = tmp_path / "python"
    py.mkdir()
    old = {"module": "sverify", "navbar_style": "sky", "jupyter": "python3", "parser": "numpy"}
    (py / "great-docs.yml").write_text(yaml.safe_dump(old), encoding="utf-8")
    config = dv.versions_config(dv.releases(["v0.10.1"]))
    dv.prepare(tmp_path, config)
    cfg = yaml.safe_load((py / "great-docs.yml").read_text(encoding="utf-8"))
    assert "navbar_style" not in cfg and "jupyter" not in cfg
    assert cfg["parser"] == "numpy" and cfg["versions"] == config
    assert cfg["favicon"] == "assets/favicon.svg"
    assert (py / "assets" / "logo.svg").is_file()
    assert (py / "scripts" / "ci" / "docs_no_web_fonts.py").is_file()
