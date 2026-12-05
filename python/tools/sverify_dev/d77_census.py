"""The catalogue's D77 census (#2987, ruling 342 B4): per engine, how many catalogue plans
the checker puts on branch (i) (the run over the engine's approximate table) and on
branch (ii) (the earlier statement), and why plans stay on (ii) (the report's
`d77_branch`).

    python -m sverify_dev.d77_census          # the counts, as JSON
"""

from __future__ import annotations

import json
from collections import Counter

import sverify
from sverify_dev.catalogue import build, contract, load_queries, load_schemas, tables

ENGINES = ("duckdb", "polars", "spark")


def census() -> dict:
    schemas = load_schemas()
    branches = {e: Counter() for e in ENGINES}
    reasons = {e: Counter() for e in ENGINES}
    #: Per engine, each moved option's plans without its basis, and those it alone holds
    #: on (ii); and the plans correcting entries alone hold (ruling 357 E2).
    unbased = {e: Counter() for e in ENGINES}
    alone = {e: Counter() for e in ENGINES}
    entries_alone = Counter()
    skipped = Counter()
    for q in load_queries():
        if q.not_expressible is not None:
            skipped["not expressible"] += 1
            continue
        try:
            query = build(q, schemas, "native")
            inputs = tables(schemas, q.dataset, "native") if isinstance(query, str) else None
            requires, ensures = (
                contract(q, schemas, "native") if q.requires is not None else (None, [])
            )
            report = sverify.verify(query, requires=requires, ensures=ensures, tables=inputs)
        except Exception as e:  # noqa: BLE001 - a census counts every outcome
            skipped[type(e).__name__] += 1
            continue
        got = report._d77_branch or {}
        for e in ENGINES:
            b = got.get(e) or {"branch": "none", "reasons": []}
            branches[e][b["branch"]] += 1
            for r in b["reasons"]:
                reasons[e][r.split(":")[0]] += 1
            options = [
                o.strip()
                for r in b["reasons"]
                if r.startswith("no basis:")
                for o in r.removeprefix("no basis:").split(",")
            ]
            for o in options:
                unbased[e][o] += 1
            if len(b["reasons"]) == 1 and len(options) == 1:
                alone[e][options[0]] += 1
            if len(b["reasons"]) == 1 and b["reasons"][0].startswith("correcting entries"):
                entries_alone[e] += 1
    return {
        "branches": {e: dict(c) for e, c in branches.items()},
        "reasons": {e: dict(c.most_common()) for e, c in reasons.items()},
        "unbased": {e: dict(c.most_common()) for e, c in unbased.items()},
        "held_alone_by_option": {e: dict(c.most_common()) for e, c in alone.items()},
        "held_by_entries_alone": dict(entries_alone),
        "skipped": dict(skipped),
    }


def main() -> None:
    print(json.dumps(census(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
