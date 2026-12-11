"""The docs site's generated pages (`scripts/ci/docs_pages.py`, run by `poe docs-build`):
every ledger entry has its anchor, and every link between entries resolves."""

import html
import importlib.util
import json
import re
import sys
from pathlib import Path

import pytest


def _facts():
    """`sverify_dev.facts`, which needs jsonschema: the repository's tests
    import it where they use it (the wheel's tests skip those)."""
    from sverify_dev import facts

    return facts


ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "python" / "scripts" / "ci" / "docs_pages.py"

#: The Wheels workflow runs these tests against the installed wheel, with only
#: `python/tests` copied out: there the ledgers and the script are not here.
pytestmark = pytest.mark.skipif(not SCRIPT.is_file(), reason="the repository is not here")


@pytest.fixture(scope="module")
def pages(tmp_path_factory):
    spec = importlib.util.spec_from_file_location("docs_pages", SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules["docs_pages"] = module
    spec.loader.exec_module(module)
    out = tmp_path_factory.mktemp("site")
    module.write(out)
    return {p.relative_to(out).as_posix(): p.read_text() for p in out.rglob("*.*")}


def _ids(pattern: str) -> set[str]:
    return {json.loads(p.read_text())["id"] for p in ROOT.glob(pattern)}


def _page(name: str) -> str:
    """A section page's name on the site: Great Docs drops the number."""
    return re.sub(r"^\d+-", "", name)


def test_landing_page_shows_the_example_and_the_ledgers_counts(pages):
    """The landing page shows the example's transform and verdict, with the
    counterexample, and counts the ledgers' entries at build time."""
    module = sys.modules["docs_pages"]
    index = pages["index.md"]
    code, verdict = module.example()
    assert html.escape(code) in index
    assert "Counterexample" in index
    assert "orders(id, customer, amount) = [(0, &#x27;&#x27;, 11)]" in index
    bugs = len(list(ROOT.glob("docs/upstream/bugs/*.json")))
    assert f"{bugs} upstream bugs and spec gaps, and {len(_facts().load())} engine facts" in index
    assert "Substrait" not in index and "Lean" not in index


def test_landing_page_links_resolve(pages):
    """Each link of the landing page names a page the site has, or a file of the
    repository on GitHub that is there."""
    module = sys.modules["docs_pages"]
    have = {f"{Path(k).parent}/{_page(Path(k).stem)}.html" for k in pages}
    for target in re.findall(r'href="([^"#]+)', pages["index.md"]):
        if target.startswith(module.BLOB):
            assert (ROOT / target.removeprefix(module.BLOB + "/")).exists(), target
        elif target.endswith(".html") and "/" in target:
            assert target in have, target


def test_landing_example_gets_its_verdict():
    """The verdict the landing page shows is the checker's: applying the example
    refuses it, and its report reads `VERDICT`."""
    sv = pytest.importorskip("sverify")
    path = SCRIPT.with_name("docs_landing_example.py")
    spec = importlib.util.spec_from_file_location("docs_landing_example", path)
    assert spec is not None and spec.loader is not None
    example = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(example)
    with pytest.raises(sv.errors.VerificationError):
        example.orders.pipe(example.big_orders)
    assert example.big_orders.report.details() == example.VERDICT


def test_every_entry_has_an_anchor(pages):
    text = "\n".join(pages.values())
    anchors = set(re.findall(r"\{#([A-Za-z0-9_.-]+)\}", text))
    assert _ids("docs/upstream/bugs/*.json") <= anchors
    assert {f["id"] for f in _facts().load().values()} <= anchors


def test_links_between_pages_resolve(pages):
    names = {_page(Path(k).name): v for k, v in pages.items() if k.startswith("ledgers/")}
    for name, text in names.items():
        for page, anchor in re.findall(r"\]\(([a-z-]+\.md)#([A-Za-z0-9_.-]+)\)", text):
            assert page in names, (name, page)
            assert f"{{#{anchor}}}" in names[page], (name, page, anchor)


def test_links_between_sections_resolve(pages):
    """A link from one page to another the site has names a page that is there:
    `name.md` in its own section, `../section/name.md` in another."""
    have = {f"{Path(k).parent}/{_page(Path(k).name)}" for k in pages}
    for key, text in pages.items():
        section = str(Path(key).parent)
        for target in re.findall(r"\]\((\.\./[a-z-]+/[a-z-]+\.md|[a-z-]+\.md)(?:#[^)]*)?\)", text):
            page = target[3:] if target.startswith("../") else f"{section}/{target}"
            assert page in have, (key, target)


def test_no_relative_links_to_the_repository(pages):
    """Links to other files of the repository point at GitHub: the site has
    only these pages."""
    for name, text in pages.items():
        for target in re.findall(r"\]\(([^)\s]+)\)", text):
            if re.match(r"^[a-z]+:|^#|^<", target):
                continue
            assert re.match(r"^(\.\./[a-z-]+/)?[a-z-]+\.md(#|$)", target), (name, target)


def test_the_docs_pages_are_on_the_site(pages):
    """Each page of `DOC_SECTIONS` is rendered with GitHub's anchors, so the
    links of `docs/` (`core-semantics.md#d13-choosing-the-route`) land."""
    module = sys.modules["docs_pages"]
    for section, entries in module.DOC_SECTIONS.items():
        for n, (path, title, _) in enumerate(entries, start=1):
            page = pages[f"{section}/{n:02d}-{Path(path).stem}.md"]
            assert page.startswith(f'---\ntitle: "{title}"'), path
            assert "from: markdown+gfm_auto_identifiers" in page, path


def test_the_map_lists_every_page_once():
    """`docs/README.md` maps every page of `docs/` and every notebook to its
    kind, once (#751)."""
    text = (ROOT / "docs" / "README.md").read_text()
    targets = re.findall(r"\]\(([^)#\s]+)", text)
    pages = sorted(ROOT.glob("docs/*.md")) + sorted(ROOT.glob("docs/notebooks/0*.py"))
    for page in pages:
        if page.name == "README.md":
            continue
        link = page.relative_to(ROOT / "docs").as_posix()
        rows = [
            line for line in text.splitlines() if line.startswith("| [") and f"]({link})" in line
        ]
        assert len(rows) == 1, (link, len(rows))
    for target in targets:
        if not re.match(r"^[a-z]+:", target):
            assert (ROOT / "docs" / target).resolve().exists(), target


def test_the_examples_page_is_getting_started(pages):
    page = pages["examples/examples.md"]
    assert page.startswith('---\ntitle: "Getting started"')
    assert "## 8. Substrait's own semantics" in page


def test_the_index_has_one_short_row_per_entry(pages):
    """The index's table is HTML with a plain one-line summary per entry, so
    no entry's Markdown (an unbalanced backtick, a `|`) can break it."""
    index = pages["ledgers/index.qmd"]
    rows = re.findall(r"^<tr><td><a href=\"[^\"]+#([^\"]+)\">", index, re.M)
    ids = _ids("docs/upstream/bugs/*.json") | {f["id"] for f in _facts().load().values()}
    assert sorted(rows) == sorted(ids)
    for cell in re.findall(r"<td>([^<]*)</td>", index):
        assert len(cell) <= 200, cell
        assert "`" not in cell, cell


def test_pipe_tables_are_well_formed(pages):
    """Every row of a Markdown table has its header's columns and balanced
    code spans."""
    for name, text in pages.items():
        width = None
        for line in text.splitlines():
            if not line.startswith("|"):
                width = None
                continue
            cells = re.split(r"(?<!\\)\|", line.strip())[1:-1]
            width = width or len(cells)
            assert len(cells) == width, (name, line[:120])
            assert all(c.count("`") % 2 == 0 for c in cells), (name, line[:120])
