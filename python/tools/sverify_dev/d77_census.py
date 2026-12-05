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
    return {
        "branches": {e: dict(c) for e, c in branches.items()},
        "reasons": {e: dict(c.most_common()) for e, c in reasons.items()},
        "skipped": dict(skipped),
    }


def main() -> None:
    print(json.dumps(census(), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
