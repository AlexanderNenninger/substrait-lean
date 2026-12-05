"""The catalogue's D77 census (#2987, ruling 342 B4): per engine, how many catalogue plans
the checker puts on branch (i) (the run over the engine's approximate table) and on
branch (ii) (the earlier statement), and why plans stay on (ii) (the report's
`d77_branch`, which the checker writes only where the request asks for it).

    python -m sverify_dev.d77_census          # the counts, as JSON
"""

from __future__ import annotations

import json
from collections import Counter, defaultdict

import sverify
from sverify_dev.catalogue import build, contract, load_queries, load_schemas, tables


def branches(report: sverify.Report) -> dict[str, dict]:
    """Per engine, the plan's branch of D77 and why it stays on (ii): the report's
    contract checked again with `"d77_branch": true`, the request that asks for it."""
    from sverify._checker import run_checker

    if report._contract is None:
        raise ValueError("the report keeps no contract")
    code, out, err = run_checker(
        ("--contract",), json.dumps({**report._contract, "d77_branch": True})
    )
    if code not in (0, 4):
        raise RuntimeError(f"the checker failed: {err.strip()}")
    return json.loads(out).get("d77_branch") or {}


def census() -> dict:
    schemas = load_schemas()
    # The engines are the report's own (`d77_branch`'s keys), not a list kept here.
    taken: defaultdict[str, Counter] = defaultdict(Counter)
    reasons: defaultdict[str, Counter] = defaultdict(Counter)
    #: Per engine, each moved option's plans without its basis, and those it alone holds
    #: on (ii); and the plans correcting entries alone hold (ruling 357 E2).
    unbased: defaultdict[str, Counter] = defaultdict(Counter)
    alone: defaultdict[str, Counter] = defaultdict(Counter)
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
            got = branches(report)
        except Exception as e:  # noqa: BLE001 - a census counts every outcome
            skipped[type(e).__name__] += 1
            continue
        for e, b in got.items():
            taken[e][b["branch"]] += 1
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
        "branches": {e: dict(c) for e, c in taken.items()},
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
