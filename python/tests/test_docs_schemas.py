"""`scripts/ci/docs_versions.py` serves each published schema on the docs site
at every format version it validates (#3330)."""

import hashlib
import importlib.util
import json
import sys

import pytest

from _repo import ROOT, needs_repo

SCRIPT = ROOT / "python" / "scripts" / "ci" / "docs_versions.py"

pytestmark = needs_repo


@pytest.fixture(scope="module")
def script():
    spec = importlib.util.spec_from_file_location("docs_versions_schemas", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["docs_versions_schemas"] = module
    spec.loader.exec_module(module)
    return module


def test_each_schema_is_served_at_each_version_it_reads(script, tmp_path):
    written = script.publish_schemas(tmp_path)
    served = {p.relative_to(tmp_path / "schemas").as_posix() for p in written}
    for name in script.PUBLISHED_SCHEMAS:
        src = script.SCHEMAS / f"{name}.schema.json"
        schema = json.loads(src.read_text(encoding="utf-8"))
        for v in script.schema_versions(schema):
            path = tmp_path / "schemas" / name / f"{v}.json"
            old = script.SCHEMAS_ARCHIVE / name / f"{v}.json"
            assert path.read_bytes() == (old if old.exists() else src).read_bytes()
    # The versioned `$id`s name a path the site serves, under its own root.
    for name in ("openlineage-contract-facet", "refresh", "quarantine"):
        schema = json.loads((script.SCHEMAS / f"{name}.schema.json").read_text(encoding="utf-8"))
        assert schema["$id"].split("/schemas/", 1)[1] in served
    assert {"report/5.json", "cli/2.json", "openlineage-contract-facet/1.json"} <= served


#: The archived schemas, as the releases that shipped them did: never edited.
ARCHIVED = {
    "openlineage-contract-facet/1.json": (
        "b6e1b56d6b824e71650e8ec225cfb32393c9f0a4f2260fe052f8e6c9177385df"
    ),
    "refresh/1.json": "0094423864fce88f3d3b23714f80a962a6072dc102d57bc5c0a7cb7c45718c0c",
}


def test_an_archived_schema_never_changes(script, tmp_path):
    archive = script.SCHEMAS_ARCHIVE
    files = {p.relative_to(archive).as_posix(): p for p in archive.glob("*/*.json")}
    assert {k: hashlib.sha256(p.read_bytes()).hexdigest() for k, p in files.items()} == ARCHIVED
    script.publish_schemas(tmp_path)
    for k, digest in ARCHIVED.items():
        served = (tmp_path / "schemas" / k).read_bytes()
        assert hashlib.sha256(served).hexdigest() == digest


def test_the_contract_facet_url_is_served(script, tmp_path):
    from sverify import openlineage

    served = {p.relative_to(tmp_path).as_posix() for p in script.publish_schemas(tmp_path)}
    assert openlineage.FACET_SCHEMA_URL.split("/substrait-lean/", 1)[1] in served


def test_the_archived_refresh_schema_reads_a_format_1_file(script):
    """v0.8.0's refresh schema, the last served at `refresh/1.json`, reads the
    refresh report v0.8.0 wrote. v0.7.1's schema differs from it only by one
    optional property (`credentials`) and a description, so it reads v0.7.1's
    too."""
    jsonschema = pytest.importorskip("jsonschema")
    schema = json.loads((script.SCHEMAS_ARCHIVE / "refresh" / "1.json").read_text(encoding="utf-8"))
    report = ROOT / "python" / "tests" / "formats" / "0.8.0" / "quarantine" / "refresh.json"
    jsonschema.Draft202012Validator(schema).validate(json.loads(report.read_text(encoding="utf-8")))
