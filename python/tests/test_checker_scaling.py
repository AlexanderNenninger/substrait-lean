"""The checker's cost stays about linear in an expression's size (#1877).

`x IN (...)` is a left-nested chain of `OR`s. `Expr.absD` once evaluated the
left operand of each `OR` several times, so the cost multiplied with every
literal: 3 s for 11 strings, minutes for 13. A list of 60 now takes well under
a second. The test runs the check in a subprocess with a timeout, so a
regression fails it rather than stalling the worker.
"""

import subprocess
import sys
import textwrap

SCRIPT = textwrap.dedent(
    """
    import ibis
    import sverify as sv

    t = ibis.table({"s": "string", "a": "int64"}, name="t")
    for lits in ([f"v{i % 3}" for i in range(60)], [f"v{i}" for i in range(60)]):
        sv.verify(t.filter(t.s.isin(lits)))
    """
)


def test_a_long_in_list_checks_quickly():
    subprocess.run([sys.executable, "-c", SCRIPT], check=True, timeout=60)


LONG = textwrap.dedent(
    """
    import ibis
    import sverify as sv

    t = ibis.table({"s": "string", "a": "int64"}, name="t")
    report = sv.verify(t.filter(t.s.isin([f"v{i}" for i in range(5000)])))
    assert str(report.verdict) == "proved", report.verdict
    """
)


def test_a_list_of_5000_literals_verifies():
    """The written plan keeps `x IN (...)` one flat `or` of equalities. As a
    chain of `OR`s it nested four JSON levels per literal, and from about
    3,000 literals Python's JSON decoder raised `RecursionError` (#3370);
    the checker's time grew with the square of the list's length (#1902)."""
    subprocess.run([sys.executable, "-c", LONG], check=True, timeout=60)
