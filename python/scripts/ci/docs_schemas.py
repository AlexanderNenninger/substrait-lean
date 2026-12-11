"""Publish sverify's JSON schemas on the built docs site (`great-docs/_site`).

Each schema is served at `schemas/<name>/<version>.json`, for every format
version it validates: its `format` property's `const` or `enum`, or the
version its `$id` names. The site is rebuilt from the tree on every deploy, so
a version stays served after a newer one arrives, by the schema that still
accepts it. A version a release shipped with a schema of its own is served
from `docs/schemas-archive/<name>/<version>.json` instead, byte for byte as
that release shipped it. The files are copies, unchanged: their `$id`s stay
what the package and the events it writes name (#3330).

    python scripts/ci/docs_schemas.py great-docs/_site
"""

from __future__ import annotations

import json
import re
import shutil
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parents[3]
SCHEMAS = REPO / "python" / "src" / "sverify" / "schemas"
#: The schemas of formats released before the current one, as each last shipped.
ARCHIVE = REPO / "docs" / "schemas-archive"
#: The schemas the site serves: the formats sverify writes for others to read.
PUBLISHED = ("openlineage-contract-facet", "refresh", "quarantine", "cli", "report")


def versions(schema: dict) -> list[int]:
    """The format versions `schema` validates."""
    fmt = schema.get("properties", {}).get("format", {})
    if "const" in fmt:
        return [fmt["const"]]
    if "enum" in fmt:
        return sorted(fmt["enum"])
    m = re.search(r"/(\d+)\.json$", schema["$id"])
    if m is None:
        raise ValueError(f"{schema['$id']}: no format version in the schema or its $id")
    return [int(m[1])]


def publish(site: Path) -> list[Path]:
    """Copy each published schema to `site/schemas/<name>/<version>.json`: the
    archived versions as archived, the others from the current schema."""
    written = []
    for name in PUBLISHED:
        archived = {int(p.stem): p for p in (ARCHIVE / name).glob("*.json")}
        src = SCHEMAS / f"{name}.schema.json"
        current = versions(json.loads(src.read_text(encoding="utf-8")))
        for v in sorted({*archived, *current}):
            dest = site / "schemas" / name / f"{v}.json"
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(archived.get(v, src), dest)
            written.append(dest)
    return written


if __name__ == "__main__":
    for path in publish(Path(sys.argv[1])):
        print(path)
