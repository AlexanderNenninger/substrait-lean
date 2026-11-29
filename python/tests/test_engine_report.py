"""The verdict under an engine's own profile (`Report.meaning`, #2545, rulings
308 to 310): the reference's proof carries over where every option the plan
reads is transferred or unreached, each unreached option names its basis, an
option with none leaves the plan unproved under the profile, and an option the
model does not read the engine's table at fails closed."""

import ibis
import pytest
from ibis import _

import sverify as sv
from sverify import routes

ENGINES = [
    e for e in ("duckdb", "polars", "spark") if e in routes._options_json().get("profiles", {})
]
SCHEMA = ibis.schema({"k": "int64", "i": "int64", "x": "float64"})


def _verify(expr, engine: str, **kw) -> sv.Report:
    return sv.verify(expr, requires={"t": [_.i.between(-100, 100), _.k.between(0, 9)]},
                     semantics=engine, **kw)  # fmt: skip


@pytest.mark.parametrize("engine", ["polars", "spark"])
def test_an_integer_plan_is_proved_under_the_engine_s_profile(engine: str) -> None:
    """Integer arithmetic within its bounds: the issue analysis reports none, and no
    double occurs, so the options the engine moves at are unreached."""
    pytest.importorskip(f"sverify_{engine}")
    t = ibis.table(SCHEMA, name="t")
    r = _verify(t.select(y=t.i + t.k), engine, ensures=[_.y <= 109])
    assert r.meaning is not None and r.meaning.profile == engine, str(r)
    assert r.meaning.proved and not r.meaning.open, r.meaning
    assert r.semantics == "portable"


def test_a_double_sum_is_not_proved_under_polars() -> None:
    """A double `SUM`'s order has no basis (its scope is every call), so the
    postconditions stay unproved under the profile, naming the option."""
    pytest.importorskip("sverify_polars")
    t = ibis.table(SCHEMA, name="t")
    r = sv.verify(t.group_by("k").aggregate(s=t.x.sum()),
                  requires={"t": [_.x.between(0.0, 1.0), _.k.between(0, 9)]},
                  ensures=[_.k >= 0], semantics="polars")  # fmt: skip
    assert r.meaning is not None and not r.meaning.proved
    assert "sum_order" in r.meaning.open
    assert "under polars's own profile: not proved" in r.details()


@pytest.mark.parametrize("engine", ["duckdb", "polars", "spark"])
def test_an_unmodelled_option_fails_closed(engine: str) -> None:
    """An option `AllowedI` does not read the engine's table at is never
    absorbed (ruling 289 N2), even where no double occurs: a grouping key reads
    `rel.keys`, which Polars's table leaves unmodelled until its key row lands."""
    pytest.importorskip(f"sverify_{engine}")
    profile = routes._options_json().get("profiles", {}).get(engine)
    if profile is None:
        pytest.skip(f"the checker has no profile {engine}")
    unmodelled = {tuple(p) for p in profile["unmodelled"]}
    assert unmodelled <= {("rel.keys", "zero_sign"), ("rel.keys", "nan_equality")}, unmodelled
    t = ibis.table(SCHEMA, name="t")
    r = _verify(t.group_by("k").aggregate(n=t.i.count()), engine, ensures=[_.n >= 0])
    assert r.meaning is not None
    for _group, option in unmodelled:
        assert option in r.meaning.open and option not in r.meaning.bases, r.meaning
