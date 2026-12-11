"""`scripts/ci/docs_schemas.py` serves each published schema on the docs site
at every format version it validates (#3330)."""

import importlib.util
import json
import sys

import pytest

from _repo import ROOT, needs_repo

SCRIPT = ROOT / "python" / "scripts" / "ci" / "docs_schemas.py"

pytestmark = needs_repo


@pytest.fixture(scope="module")
def script():
    spec = importlib.util.spec_from_file_location("docs_schemas", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["docs_schemas"] = module
    spec.loader.exec_module(module)
    return module


def test_each_schema_is_served_at_each_version_it_reads(script, tmp_path):
    written = script.publish(tmp_path)
    served = {p.relative_to(tmp_path / "schemas").as_posix() for p in written}
    for name in script.PUBLISHED:
        src = script.SCHEMAS / f"{name}.schema.json"
        schema = json.loads(src.read_text(encoding="utf-8"))
        for v in script.versions(schema):
            path = tmp_path / "schemas" / name / f"{v}.json"
            assert path.read_bytes() == src.read_bytes()
    # The versioned `$id`s name a path the site serves, under its own root.
    for name in ("openlineage-contract-facet", "refresh", "quarantine"):
        schema = json.loads((script.SCHEMAS / f"{name}.schema.json").read_text(encoding="utf-8"))
        assert schema["$id"].split("/schemas/", 1)[1] in served
    assert {"report/5.json", "cli/2.json", "refresh/1.json"} <= served


def test_the_contract_facet_url_is_served(script, tmp_path):
    from sverify import openlineage

    served = {p.relative_to(tmp_path).as_posix() for p in script.publish(tmp_path)}
    assert openlineage.FACET_SCHEMA_URL.split("/substrait-lean/", 1)[1] in served
