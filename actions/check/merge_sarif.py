"""Merge SARIF logs into one log with one run: `merge_sarif.py OUT IN...`.

Code scanning takes one run per category, and the action checks each target with its own
`sverify check` (or `sverify-dbt check`). The rules are the union by id, and each result's
`ruleIndex` points into it; the results are concatenated. A log that is not JSON (a target that
failed before it wrote one) is skipped, and the job's exit code says so.

`merge_sarif.py --rebase DIR LOG` prefixes each result's file with DIR, in place: sverify-dbt
names a model's file from the dbt project's root, and code scanning reads paths from the
repository's."""

import json
import sys


def merge(logs: list[dict]) -> dict:
    out = logs[0]
    run = out["runs"][0]
    rules = {r["id"]: r for r in run["tool"]["driver"].get("rules", [])}
    results = list(run.get("results", []))
    for log in logs[1:]:
        for other in log["runs"]:
            for r in other["tool"]["driver"].get("rules", []):
                rules.setdefault(r["id"], r)
            results.extend(other.get("results", []))
    run["tool"]["driver"]["rules"] = list(rules.values())
    index = {rule_id: i for i, rule_id in enumerate(rules)}
    for r in results:
        if "ruleIndex" in r:
            r["ruleIndex"] = index[r["ruleId"]]
    run["results"] = results
    out["runs"] = [run]
    return out


def rebase(log: dict, prefix: str) -> dict:
    for run in log["runs"]:
        for r in run.get("results", []):
            for loc in r.get("locations", []):
                artifact = loc["physicalLocation"]["artifactLocation"]
                artifact["uri"] = f"{prefix.rstrip('/')}/{artifact['uri']}"
    return log


def main(argv: list[str]) -> int:
    if argv[1] == "--rebase":
        prefix, path = argv[2], argv[3]
        try:
            with open(path, encoding="utf-8") as f:
                log = json.load(f)
        except json.JSONDecodeError:
            return 0
        if prefix.rstrip("/") not in ("", "."):
            with open(path, "w", encoding="utf-8") as f:
                json.dump(rebase(log, prefix), f, indent=2)
        return 0
    logs = []
    for path in argv[2:]:
        try:
            with open(path, encoding="utf-8") as f:
                logs.append(json.load(f))
        except json.JSONDecodeError:
            print(f"::warning::{path} is not SARIF", file=sys.stderr)
    if not logs:
        return 0
    with open(argv[1], "w", encoding="utf-8") as f:
        json.dump(merge(logs), f, indent=2)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
