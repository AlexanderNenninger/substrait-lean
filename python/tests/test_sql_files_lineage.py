"""Public projects' `.sql` files through `sverify check` (#1362), and public
OpenLineage events through `sverify.openlineage.read`, against the ledger
`sql_files_lineage.json` (`sverify_dev.sql_files_lineage`). An entry with
`bug` pins a wrong outcome; a fix changes the entry, and the ledger is
rewritten with `python -m sverify_dev.sql_files_lineage --write`."""

from __future__ import annotations

import functools
import json
from typing import Any

import pytest

from _repo import needs_repo

pytest.importorskip("yaml")


def _corpus() -> tuple[tuple[Any, ...], tuple[str, ...]]:
    """The cases and items; none outside the repository (`needs_repo`)."""
    try:
        from sverify_dev import sql_files_lineage as corpus
    except ImportError:
        return (), ()
    return corpus.SQL_CASES, corpus.OL_ITEMS


CASES, ITEMS = _corpus()


@functools.cache
def _ledger() -> dict[str, Any]:
    from sverify_dev import sql_files_lineage as corpus

    return json.loads(corpus.LEDGER.read_text())


@functools.cache
def _lineage() -> dict[str, Any]:
    from sverify_dev import sql_files_lineage as corpus

    return corpus.lineage_entries()


@needs_repo
@pytest.mark.parametrize("case", CASES, ids=lambda c: c.key)
def test_a_sql_file_checks_as_the_ledger_says(case) -> None:
    from sverify_dev import sql_files_lineage as corpus

    assert corpus.check(case) == _ledger()["sql"][case.key]


@needs_repo
@pytest.mark.parametrize("key", ITEMS)
def test_an_openlineage_item_reads_as_the_ledger_says(key: str) -> None:
    assert _lineage()[key] == _ledger()["lineage"][key]


@needs_repo
def test_the_ledger_covers_the_corpus_and_explains_each_gap() -> None:
    from sverify_dev import sql_files_lineage as corpus

    ledger = _ledger()
    assert set(ledger["sql"]) == {c.key for c in CASES}
    assert set(ledger["lineage"]) == set(ITEMS)
    assert ledger["summary"] == corpus.summary(ledger["sql"], ledger["lineage"])
    used = {c.file for c in CASES} | {c.schema for c in CASES}
    on_disk = {
        str(p.relative_to(corpus.SQL_DIR))
        for p in corpus.SQL_DIR.rglob("*")
        if p.suffix in (".sql", ".yaml")
    }
    assert on_disk <= used, on_disk - used
    for key, e in ledger["sql"].items():
        refused = e.get("refused")
        if refused and "bug" not in e:
            assert refused.get("issue") or refused.get("design"), key
        if "bug" in e:
            assert "issue to file" in e["bug"] or "same issue" in e["bug"], key
    for key, e in ledger["lineage"].items():
        for d in e["datasets"].values():
            # Another tool's assertions never become requires; only a
            # sverify facet's re-proved postconditions do.
            assert not d.get("requires") or key.startswith("sverify:"), key
            assert not d.get("unsupported") or "bug" in e, key
    for folder in (corpus.SQL_DIR / "jaffle_shop", corpus.OL_DIR):
        assert (folder / "LICENSE").is_file() and (folder / "SOURCE").is_file()
