"""`check`'s output for CI systems (#793): GitHub's workflow commands
(annotations on a pull request's lines), SARIF 2.1.0 (code scanning) and
JUnit XML. The first two are views of the same findings."""

from __future__ import annotations

import json
from collections.abc import Iterable, Mapping
from typing import Any
from xml.sax.saxutils import escape, quoteattr

from sverify.cli import _explain

SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"
INFO_URI = "https://github.com/AlexanderNenninger/sverify"
_GITHUB_LEVEL = {"error": "error", "warning": "warning", "note": "notice"}


def _escape_data(s: str) -> str:
    return s.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")


def _escape_property(s: str) -> str:
    return _escape_data(s).replace(":", "%3A").replace(",", "%2C")


def _title(f: Mapping[str, Any]) -> str:
    return f"sverify {f['code']}" + (f": {f['item']}" if f.get("item") else "")


def github(findings: Iterable[Mapping[str, Any]]) -> str:
    """One workflow command per finding: `::error file=…,line=…,title=…::…`,
    which GitHub shows as an annotation on a pull request's lines.

    Args:
        findings: What is wrong, one mapping each, with the keys of a finding
            in `cli.schema.json` (`code`, `level`, `message`, `item`, `line`,
            `counterexample`) and the `file` it is in.

    Returns:
        The commands, one per line.
    """
    lines = []
    for f in findings:
        props = [f"file={_escape_property(f['file'])}"]
        if f.get("line"):
            props.append(f"line={f['line']}")
        props.append(f"title={_escape_property(_title(f))}")
        text = f["message"] + (
            f"\ncounterexample: {f['counterexample']}" if "counterexample" in f else ""
        )
        lines.append(f"::{_GITHUB_LEVEL[f['level']]} {','.join(props)}::{_escape_data(text)}")
    return "\n".join(lines)


def _fix(file: str, edits: list[tuple[int, int, str]]) -> dict[str, Any]:
    """A SARIF fix: the edits, as byte ranges of `file`, that state a
    transform's needed preconditions in its `requires=` (`check --fix`)."""
    return {
        "description": {"text": "state the needed preconditions in requires="},
        "artifactChanges": [
            {
                "artifactLocation": {"uri": file},
                "replacements": [
                    {
                        "deletedRegion": {"byteOffset": start, "byteLength": end - start},
                        "insertedContent": {"text": text},
                    }
                    for start, end, text in sorted(edits)
                ],
            }
        ],
    }


def sarif(
    findings: Iterable[Mapping[str, Any]],
    *,
    version: str,
    tool: str = "sverify",
    fixes: Mapping[str, list[tuple[int, int, str]]] | None = None,
) -> str:
    """A SARIF 2.1.0 log with one run: sverify's rules (its codes, with
    `explain`'s text) and one result per finding.

    Args:
        findings: As `github` takes them.
        version: The tool's version.
        tool: The tool's name in the log.
        fixes: The edits that place each transform's needed preconditions, by
            transform: the first `needs` result of the transform carries them
            as a SARIF fix.

    Returns:
        The log as JSON text.
    """
    fixes = dict(fixes or {})
    results = list(findings)
    codes = sorted({r["code"] for r in results})
    rules = [
        {
            "id": code,
            "name": code,
            "shortDescription": {"text": code.replace("_", " ")},
            "fullDescription": {"text": _explain.explain(code) or code},
            "helpUri": f"{INFO_URI}/blob/main/docs/how-to-command-line.md#the-command-line",
            "defaultConfiguration": {"level": _explain.level_of(code)},
        }
        for code in codes
    ]
    index = {code: i for i, code in enumerate(codes)}
    out = []
    for r in results:
        file = r["file"]
        loc: dict[str, Any] = {"artifactLocation": {"uri": file}}
        if r.get("line"):
            loc["region"] = {"startLine": r["line"]}
        props = {
            k: r[k]
            for k in ("item", "nodes", "condition", "counterexample", "hint", "table")
            if r.get(k)
        }
        result: dict[str, Any] = {
            "ruleId": r["code"],
            "ruleIndex": index[r["code"]],
            "level": r["level"],
            "message": {"text": r["message"]},
            "locations": [{"physicalLocation": loc}],
        }
        if props:
            result["properties"] = props
        if r["code"] == "needs" and (edits := fixes.pop(str(r.get("item")), None)):
            result["fixes"] = [_fix(file, edits)]
        out.append(result)
    driver = {"name": tool, "version": version, "informationUri": INFO_URI, "rules": rules}
    log = {
        "$schema": SARIF_SCHEMA,
        "version": "2.1.0",
        "runs": [{"tool": {"driver": driver}, "results": out}],
    }
    return json.dumps(log, indent=2)


def junit(suites: Mapping[str, Iterable[Mapping[str, Any]]]) -> str:
    """JUnit XML: a suite per key, a case per entry.

    Args:
        suites: The cases of each suite, by the suite's name. A case has a
            `name`, a `status` (`"passed"`, `"failed"` or `"skipped"`), a
            `message` for the other two and the `text` of a failure.

    Returns:
        The document.
    """
    out = []
    for suite, cases in suites.items():
        xml = []
        failures = skipped = 0
        cls = quoteattr(suite)
        for c in cases:
            head = f"<testcase classname={cls} name={quoteattr(c['name'])}"
            msg = quoteattr(c.get("message") or c["status"])
            if c["status"] == "failed":
                failures += 1
                text = escape(c["text"]) if c.get("text") else ""
                xml.append(f"{head}><failure message={msg}>{text}</failure></testcase>")
            elif c["status"] == "skipped":
                skipped += 1
                xml.append(f"{head}><skipped message={msg}/></testcase>")
            else:
                xml.append(f"{head}/>")
        out.append(
            f'<testsuite name={cls} tests="{len(xml)}" failures="{failures}" '
            f'skipped="{skipped}">' + "".join(xml) + "</testsuite>"
        )
    return '<?xml version="1.0" encoding="UTF-8"?>\n<testsuites>' + "".join(out) + "</testsuites>"


def merge_sarif(logs: list[dict[str, Any]]) -> dict[str, Any]:
    """SARIF logs as one log with one run, as code scanning takes one run per
    category: the rules are the union by id, each result's `ruleIndex` points
    into it, and the results are concatenated. The first run's tool names the
    merged one."""
    run = logs[0]["runs"][0]
    rules = {r["id"]: r for r in run["tool"]["driver"].get("rules", [])}
    results = list(run.get("results", []))
    for log in logs[1:]:
        for other in log["runs"]:
            for r in other["tool"]["driver"].get("rules", []):
                rules.setdefault(r["id"], r)
            results.extend(other.get("results", []))
    index = {rule_id: i for i, rule_id in enumerate(rules)}
    for r in results:
        if "ruleIndex" in r:
            r["ruleIndex"] = index[r["ruleId"]]
    run["tool"]["driver"]["rules"] = list(rules.values())
    run["results"] = results
    return {**logs[0], "runs": [run]}
