"""0.10.0's breaking changes, each through its 0.9.0 spelling.

`docs/stability.md` asks that a break be loud and caught by a unit test of
the old form. Each test here uses the old form and checks that it raises.
`docs/upgrading.md` ("From 0.9 to 0.10") has each migration note with an
example.

Tested elsewhere, as behaviour rather than spelling:
- a source's change that does not start at the version the pipeline holds,
  and a source read in place (`test_store_pruned.py::test_a_static_source_is_read_in_place`,
  `test_a_replaced_static_source_is_diffed_against_the_version_held`);
- a view added after the first refresh that reads a dropped column
  (`test_store_pruned.py::test_a_view_added_later_that_reads_a_dropped_column_is_refused`);
- a rerun under `zeros="exact"` over a pick
  (`test_ties.py::test_a_class_pick_reruns_under_the_default_and_not_under_exact_zeros`), and
  its tie-down (`test_ties.py::test_a_tied_down_pick_is_determined_and_reruns`).
"""

import importlib

import pytest

import sverify.errors
from sverify.engines import plan


def test_profile_pending_warning_is_gone():
    """#2545: `verify` under an engine's semantics no longer warns; the report
    holds `Report.meaning`."""
    with pytest.raises(AttributeError, match="ProfilePendingWarning"):
        getattr(sverify.errors, "ProfilePendingWarning")  # noqa: B009
    with pytest.raises(ImportError):
        exec("from sverify.errors import ProfilePendingWarning", {})


@pytest.mark.parametrize("flag", [{"guards": False}, {"unchecked": {}}])
def test_to_sql_takes_no_guards_or_unchecked(flag):
    """#2643: `sverify.engines.plan.to_sql` writes every check."""
    with pytest.raises(TypeError, match=next(iter(flag))):
        plan.to_sql({}, "duckdb", **flag)


@pytest.mark.parametrize("name", ["unique", "Report", "Unique", "Issue", "Lenses"])
def test_sverify_contracts_re_exports_nothing(name):
    """#2622: the public names `sverify.contracts` imported for its own use are
    private there; they import from `sverify` and `sverify.types`."""
    contracts = importlib.import_module("sverify.contracts")
    assert name not in vars(contracts)
    with pytest.raises(ImportError):
        exec(f"from sverify.contracts import {name}", {})
