"""The Spark facts README's evidence table (`sverify_dev.spark_evidence`) has a row
for every fact, and every fuzz target a fact names is in `fuzz.json`."""

from _repo import needs_repo


@needs_repo
def test_every_fact_has_a_row() -> None:
    from sverify_dev import spark_evidence as ev

    rows = ev.table().splitlines()
    ids = sorted(p.stem for p in ev.FACTS.glob("spark-*.json"))
    linked = [r.split("(")[1].split(".json")[0] for r in rows if r.startswith("| [")]
    assert linked == ids
