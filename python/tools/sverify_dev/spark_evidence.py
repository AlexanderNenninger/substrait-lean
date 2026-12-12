"""The evidence table of `engines/spark/facts/README.md` (#3386): for each Spark
fact its status, its strongest check, the cases of Spark's tests it links and the
fuzz results it rests on, all read from the facts' own `status`, `evidence` and
`provenance`, and from `engines/spark/probes/fuzz.json`.

Maintainer tooling (`sverify_dev`): not in the wheel, and not part of sverify's
API. The `Generated files` workflow rewrites the block on main
(`python -m sverify_dev.generated --write spark-evidence`).
"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[3]
FACTS = ROOT / "engines" / "spark" / "facts"
FUZZ = ROOT / "engines" / "spark" / "probes" / "fuzz.json"


def _cases(fact: dict[str, Any]) -> int:
    """The cases of Spark's tests a fact links: the URLs of its `engine-test` checks."""
    return sum(
        "url" in e
        for p in fact["provenance"]
        if p["method"] == "engine-test"
        for e in p["evidence"]
    )


def _fuzz(fact: dict[str, Any], results: dict[str, Any]) -> str:
    """The fuzz results as the fact says, over the targets of `fuzz.json` its check names."""
    targets = [
        t.strip()
        for p in fact["provenance"]
        if p["method"] == "fuzz"
        for e in p["evidence"]
        if e.get("file", "").endswith("fuzz.json")
        for t in e.get("note", "").split(",")
    ]
    if not targets:
        return "—"
    agree = sum(results[t]["agree"] for t in targets)
    return f"{agree} of {sum(results[t]['results'] for t in targets)}"


def render(facts: list[dict[str, Any]], results: dict[str, Any]) -> str:
    by_evidence = Counter(f["evidence"] for f in facts)
    linked = sum(_cases(f) > 0 for f in facts)
    counts = ", ".join(
        f"{n} on {lv}" for lv, n in sorted(by_evidence.items(), key=lambda kv: -kv[1])
    )
    out = [
        f"Of the {len(facts)} facts, {counts}; {linked} link cases of Spark's tests.",
        "",
        "| Fact | Status | Evidence | Spark's tests | Fuzz |",
        "|---|---|---|---|---|",
    ]
    for f in sorted(facts, key=lambda f: f["id"]):
        name = f["id"].removeprefix("spark-")
        cases = f"{_cases(f)} cases" if _cases(f) else "none"
        out.append(
            f"| [{name}]({f['id']}.json) | {f['status']} | {f['evidence']} | {cases} "
            f"| {_fuzz(f, results)} |"
        )
    return "\n".join(out)


def table() -> str:
    facts = [json.loads(p.read_text(encoding="utf-8")) for p in sorted(FACTS.glob("spark-*.json"))]
    facts = [f for f in facts if "superseded_by" not in f]
    return render(facts, json.loads(FUZZ.read_text(encoding="utf-8")))
