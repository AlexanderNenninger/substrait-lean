"""`atan2(y, x)` on Polars raises where the reference does (D76): `y` a zero and `x` a
zero or negative, `-inf` included. A NaN `x` is no such input, and its NaN passes
(polars-atan2)."""

import math

import ibis
import pytest

from sverify.engine import connect, run_plan, written_plan
from sverify.ibis_substrait import to_substrait_json

pytestmark = pytest.mark.backend("polars")

SCHEMA = ibis.schema({"k": "int64", "y": "float64", "x": "float64"})
T = ibis.table(SCHEMA, name="t")


@pytest.mark.parametrize(
    ("y", "x", "raises"),
    [
        (0.0, -1.0, True), (-0.0, -1.0, True), (0.0, -math.inf, True), (-0.0, 0.0, True),
        (0.0, math.nan, False), (-0.0, math.nan, False), (0.0, 1.0, False), (1.0, -1.0, False),
    ],
)  # fmt: skip
def test_atan2_raises_at_a_zero_and_a_non_positive_x_only(y: float, x: float, raises: bool) -> None:
    con = connect("polars")
    con.create("t", SCHEMA, [(0, y, x)])
    plan = written_plan(to_substrait_json(T.select(T.k, v=T.y.atan2(T.x))))
    if raises:
        with pytest.raises(Exception, match="domain"):
            run_plan(con, plan, "polars")
    else:
        [row] = run_plan(con, plan, "polars").to_pylist()
        want = math.atan2(y, x)
        assert math.isnan(row["v"]) if math.isnan(want) else row["v"] == want
