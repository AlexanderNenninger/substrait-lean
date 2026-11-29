"""The `sverify check` action's helpers (`actions/check/`, #770): the SARIF merge and the
summary of the proved dbt tests."""

import importlib.util

import pytest

from _repo import ROOT, needs_repo

pytestmark = needs_repo


def script(name):
    path = ROOT / "actions" / "check" / f"{name}.py"
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture(scope="module")
def merge():
    return script("merge_sarif").merge


def log(rules, results):
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {"driver": {"name": "sverify", "rules": [{"id": r} for r in rules]}},
                "results": [{"ruleId": r} for r in results],
            }
        ],
    }


def test_the_runs_merge_into_one_with_the_union_of_rules(merge):
    out = merge([log(["a", "b"], ["a"]), log(["b", "c"], ["b", "c"])])
    (run,) = out["runs"]
    assert [r["id"] for r in run["tool"]["driver"]["rules"]] == ["a", "b", "c"]
    assert [r["ruleId"] for r in run["results"]] == ["a", "b", "c"]


def test_one_log_stays_as_it_is(merge):
    one = log(["a"], ["a"])
    assert merge([one]) == log(["a"], ["a"])


def test_each_result_points_at_its_rule_in_the_merged_list(merge):
    # sverify-dbt writes `ruleIndex`; after the union a rule's place can change.
    dbt = log(["may_be_false", "needs"], ["needs"])
    dbt["runs"][0]["results"][0]["ruleIndex"] = 1
    (run,) = merge([log(["needs"], ["needs"]), dbt])["runs"]
    rules = [r["id"] for r in run["tool"]["driver"]["rules"]]
    assert rules[run["results"][1]["ruleIndex"]] == "needs"


def test_a_dbt_projects_files_are_rebased_onto_the_repository():
    one = {
        "runs": [
            {
                "results": [
                    {"locations": [{"physicalLocation": {"artifactLocation": {"uri": "m.sql"}}}]}
                ]
            }
        ]
    }
    out = script("merge_sarif").rebase(one, "dbt/shop/")
    (loc,) = out["runs"][0]["results"][0]["locations"]
    assert loc["physicalLocation"]["artifactLocation"]["uri"] == "dbt/shop/m.sql"


def test_the_summary_counts_the_proved_selector_only(tmp_path):
    pytest.importorskip("yaml")
    selectors = tmp_path / "selectors.yml"
    selectors.write_text(
        "selectors:\n"
        "- name: mine\n  definition: {method: fqn, value: x}\n"
        "- name: sverify_proved\n  definition:\n    union:\n"
        "    - {method: fqn, value: t1}\n    - {method: fqn, value: t2}\n",
        encoding="utf-8",
    )
    proved = script("dbt_summary").proved
    assert proved(str(selectors)) == ["t1", "t2"]
    assert proved(str(tmp_path / "missing.yml")) == []
