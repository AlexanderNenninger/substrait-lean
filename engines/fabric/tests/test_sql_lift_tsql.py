"""T-SQL through sverify's lift (#3016 slice 1, `sverify_fabric.sql`), ruling
F370 and F371: each construct the lift reads rests on a Fabric fact that a
Warehouse run confirmed (C1, C3), the lift reads under the reference only
(C4), and the reference's evaluation of each lifted plan gives the value the
Warehouse computes, as its fact states it. The probe recordings themselves
are private and replayed in the evidence repository (F371's amendment)."""

from __future__ import annotations

import json
from pathlib import Path

import ibis
import pyarrow as pa
import pytest

from _repo import needs_repo
from sverify import sql as sv_sql
from sverify._lean_eval import with_tables
from sverify.plan_json import Unsupported
from sverify.profiles import sql_front_end
from sverify.testing import LeanRaised, lean_values
from sverify_fabric import PLUGIN
from sverify_fabric.sql import ASSUMES, RULES, lift_tsql, tsql

MIN = -(2**31)

TABLES = {
    "t": pa.table(
        {
            "a": pa.array([1, -7, None, MIN, 7], pa.int32()),
            "b": pa.array([3, 2, 5, -1, None], pa.int64()),
            "c": pa.array([-1, 1, None, -1, 2], pa.int32()),
            "s": pa.array(["x", "x  ", "", None, " x"], pa.string()),
            "u": pa.array(["x ", "x", "  ", None, "x"], pa.string()),
            "p": pa.array([True, False, None, True, False], pa.bool_()),
        }
    ),
}
SCHEMAS = {n: ibis.Schema.from_pyarrow(t.schema) for n, t in TABLES.items()}

#: A query of each construct in `RULES` (its node class first in the key), with
#: the rows the Warehouse gives, from the construct's fact.
QUERIES: dict[str, tuple[str, list[tuple]]] = {
    # fabric-kleene: WHERE keeps the TRUE rows; AND, OR and NOT are Kleene's.
    "Where": ("SELECT a FROM t WHERE a IS NULL OR NOT (a > 0)", [(-7,), (None,), (MIN,)]),
    "And": ("SELECT a FROM t WHERE a > 0 AND b > 0", [(1,)]),
    "Or": ("SELECT a FROM t WHERE a > 5 OR b > 4", [(None,), (7,)]),
    "Not": ("SELECT a FROM t WHERE NOT (b < 3)", [(1,), (None,)]),
    "Is": ("SELECT a FROM t WHERE b IS NOT NULL AND s IS NULL", [(MIN,)]),
    "Null": ("SELECT a FROM t WHERE b = NULL OR NOT (b <> NULL)", []),
    "LT": ("SELECT a FROM t WHERE a < b", [(1,), (-7,), (MIN,)]),
    "LTE": ("SELECT a FROM t WHERE a <= c", [(-7,), (MIN,)]),
    "GT": ("SELECT b FROM t WHERE b > a", [(3,), (2,), (-1,)]),
    "GTE": ("SELECT a FROM t WHERE c >= a", [(-7,), (MIN,)]),
    # fabric-string-pad: only U+0020 pads, so ' x' isn't 'x'.
    "EQ strings": ("SELECT a FROM t WHERE s = u", [(1,), (-7,), (None,)]),
    "NEQ strings": ("SELECT a FROM t WHERE s <> 'x'", [(None,), (7,)]),
    # fabric-kleene: integers of two widths compare by value.
    "EQ integers": ("SELECT b FROM t WHERE a = 1 OR c = 2", [(3,), (None,)]),
    "NEQ integers": ("SELECT b FROM t WHERE a <> b", [(3,), (2,), (-1,)]),
    # fabric-bit: `b = 1` is `b`, `b = 0` is NOT `b`, a NULL bit neither.
    "EQ bit 0": ("SELECT a FROM t WHERE p = 0", [(-7,), (7,)]),
    "EQ bit 1": ("SELECT a FROM t WHERE (1) = p", [(1,), (MIN,)]),
    "NEQ bit 1": ("SELECT a FROM t WHERE p <> 1", [(-7,), (7,)]),
    "NEQ bit 0": ("SELECT a FROM t WHERE p <> 0", [(1,), (MIN,)]),
    "EQ bit bit": ("SELECT a FROM t WHERE p = p", [(1,), (-7,), (MIN,), (7,)]),
    # fabric-int-arith: int and bigint; a literal is an int.
    "Literal": ("SELECT 1 AS i, 'z' AS z, a FROM t WHERE a = 7", [(1, "z", 7)]),
    "Add": ("SELECT a + 1 AS r, a + b AS w FROM t WHERE a > -100", [(2, 4), (-6, -5), (8, None)]),
    "Sub": ("SELECT a - c AS r FROM t WHERE a > -100", [(2,), (-8,), (5,)]),
    "Mul": (
        "SELECT a * 2 AS r, b * a AS w FROM t WHERE a > -100",
        [(2, 3), (-14, -14), (14, None)],
    ),
    "Neg": ("SELECT -b AS r FROM t WHERE b > 0", [(-3,), (-2,), (-5,)]),
    # fabric-int-divide: truncates toward zero.
    "Div": ("SELECT a / 2 AS q, a / b AS r FROM t WHERE a > -100 AND b <> 0", [(0, 0), (-3, -3)]),
    # fabric-int-modulus: the dividend's sign.
    "Mod": ("SELECT a % 3 AS r, -7 % b AS s FROM t WHERE a > -100 AND b > 0", [(1, -1), (-1, -1)]),
}

#: Queries the Warehouse raises on, and the reference's evaluation of the lift too.
RAISES = {
    "overflow": "SELECT a * 2 AS r FROM t",
    "negation of MIN": "SELECT -a AS r FROM t",
    "zero divisor": "SELECT a / (c - c) AS r FROM t WHERE c IS NOT NULL",
    "zero modulus": "SELECT a % 0 AS r FROM t",
    "MIN / -1": "SELECT a / c AS r FROM t",
    # Where the reference's remainder is 0: the raise is the lift's (F371 M1).
    "MIN % -1": "SELECT a % c AS r FROM t",
}


def _rows(query: str) -> list[tuple]:
    rows = {n: [tuple(r.values()) for r in t.to_pylist()] for n, t in TABLES.items()}
    plan = lift_tsql(query, SCHEMAS).plan
    return lean_values(json.dumps(with_tables(plan, rows)))


@pytest.mark.parametrize("key", list(QUERIES))
def test_the_lift_gives_the_warehouse_s_value(key: str) -> None:
    """C1: the reference's value of the lifted plan is the Warehouse's."""
    query, want = QUERIES[key]
    assert sorted(_rows(query), key=repr) == sorted(want, key=repr)


@pytest.mark.parametrize("key", list(RAISES))
def test_the_lift_raises_where_the_warehouse_does(key: str) -> None:
    with pytest.raises(LeanRaised):
        _rows(RAISES[key])


def test_min_mod_minus_one_is_guarded_in_the_plan() -> None:
    """F371 M1: the raise at `MIN % -1` is written into the plan, and left out
    for a positive literal divisor."""
    guarded = json.dumps(lift_tsql("SELECT a % c AS r FROM t", SCHEMAS).plan)
    assert "sverify_raise" in guarded
    plain = json.dumps(lift_tsql("SELECT a % 3 AS r FROM t", SCHEMAS).plan)
    assert "sverify_raise" not in plain


FACTS = Path(__file__).resolve().parents[1] / "facts"


@needs_repo
def test_every_construct_rests_on_a_confirmed_fabric_fact() -> None:
    """C1 and C3: `RULES` names a Fabric fact for each construct, and the fact
    carries a confirmation from a run on a Warehouse."""
    for construct, fact in RULES.items():
        data = json.loads((FACTS / f"{fact}.json").read_text(encoding="utf-8"))
        confirmed = [
            p
            for p in data["provenance"]
            if p["method"] == "probe" and p["checked_by"] == "probe on Fabric, recorded privately"
        ]
        assert confirmed, (construct, fact)


def test_every_construct_has_its_query() -> None:
    assert set(RULES) <= {k.split()[0] for k in QUERIES}


# Weaverstack's example project (weaverstack@86d6beb): its two Warehouse items.
EXAMPLE = {
    "Reporting.OrderSummary": ibis.schema(
        {
            "Customer id": "string",
            "Customer name": "string",
            "Order count": "int64",
            "Total amount": "decimal(18, 2)",
        }
    ),
    "Reporting.CustomerRevenue": ibis.schema(
        {"Customer id": "string", "Customer name": "string", "Customer key": "int64"}
    ),
}
CUSTOMER_REVENUE = """
select s.[Customer id]
     , s.[Customer name]
     , s.[Order count]
     , s.[Total amount]
  from [Reporting].[OrderSummary] s
"""
CUSTOMER_REVENUE_PRESENT = """
select [Customer id]
     , [Customer name]
     , [Customer key]
  from [Reporting].[CustomerRevenue]
 where [Customer name] is null
    or [Customer key] is null;
"""
# The stress estate's slice-1 shape (`examples/stress/generate.py --objects 300`):
# 39 of its 157 Warehouse items, a `bit` filter or none.
STRESS = """
select p.[Id]
     , p.[Epoch]
     , p.[IsDeleted]
     , p.[Code]
     , p.[Amount]
     , p.[EventDate]
from [CoreMarketing].[Budget0089] as p
where p.[IsDeleted] = 0;
"""
STRESS_SCHEMA = {
    "CoreMarketing.Budget0089": ibis.schema(
        {
            "Id": "int64",
            "Epoch": "int32",
            "IsDeleted": "boolean",
            "Code": "string",
            "Amount": "decimal(18, 2)",
            "EventDate": "date",
        }
    )
}


@pytest.mark.parametrize(
    ("query", "schemas", "columns"),
    [
        (
            CUSTOMER_REVENUE,
            EXAMPLE,
            ["Customer id", "Customer name", "Order count", "Total amount"],
        ),
        (CUSTOMER_REVENUE_PRESENT, EXAMPLE, ["Customer id", "Customer name", "Customer key"]),
        (STRESS, STRESS_SCHEMA, ["Id", "Epoch", "IsDeleted", "Code", "Amount", "EventDate"]),
    ],
)
def test_the_census_items_lift(query: str, schemas: dict, columns: list[str]) -> None:
    """Both of the example's T-SQL items and the stress estate's slice-1 shape
    lift, keeping their bracketed names and types."""
    lifted = lift_tsql(query, schemas)
    assert list(lifted.schema) == columns
    for c in columns:
        source = next(s[c] for s in schemas.values() if c in s)
        assert lifted.schema[c] == source


def test_the_example_assumption_finds_the_rows_without_a_name_or_key() -> None:
    rows = {
        "Reporting.CustomerRevenue": [("c1", "Ann", 1), ("c2", None, 2), ("c3", "Bo", None)],
        "Reporting.OrderSummary": [],
    }
    plan = lift_tsql(CUSTOMER_REVENUE_PRESENT, EXAMPLE).plan
    got = lean_values(json.dumps(with_tables(plan, rows)))
    assert sorted(got, key=repr) == [("c2", None, 2), ("c3", "Bo", None)]


@pytest.mark.parametrize(
    "query",
    [
        # Names: the Warehouse resolves them by their case; a third part names
        # another database (F370).
        "SELECT A FROM t",
        "SELECT a FROM T",
        "SELECT x.a FROM other.dbo.t x",
        # String order and LIKE (fabric-string-pad, F371 O4 and O6), COLLATE
        # (fabric-collation-default), N'' literals.
        "SELECT a FROM t WHERE s < 'y'",
        "SELECT a FROM t WHERE s LIKE 'x%'",
        "SELECT a FROM t WHERE s = 'x' COLLATE Latin1_General_100_CI_AS",
        "SELECT a FROM t WHERE s = N'x'",
        # A bit beside anything but 0 or 1, or in arithmetic (fabric-bit).
        "SELECT a FROM t WHERE p = 2",
        "SELECT a FROM t WHERE p = a",
        "SELECT a FROM t WHERE p",
        # A condition as a value: T-SQL has none.
        "SELECT a < b AS r FROM t",
        "SELECT a FROM t WHERE (a = b) = (b = c)",
        # `+` of strings, and a literal past int, which T-SQL types as a decimal.
        "SELECT s + u AS r FROM t",
        "SELECT 3000000000 AS r FROM t",
        # Slice 2 and later: joins, keys, aggregates, CASE, CAST, CTEs, TOP.
        "SELECT t.a FROM t JOIN t AS v ON t.a = v.a",
        "SELECT a, COUNT(*) AS n FROM t GROUP BY a",
        "SELECT DISTINCT a FROM t",
        "SELECT CASE WHEN a > 0 THEN 1 ELSE 0 END AS r FROM t",
        "SELECT CAST(a AS bigint) AS r FROM t",
        "WITH w AS (SELECT a FROM t) SELECT a FROM w",
        "SELECT TOP 1 a FROM t ORDER BY a",
        "SELECT ISNULL(a, 0) AS r FROM t",
        "SELECT COALESCE(a, 0) AS r FROM t",
        "SELECT CONCAT(s, u) AS r FROM t",
        "SELECT a FROM t UNION ALL SELECT a FROM t",
        "DECLARE @x int = 1; SELECT a FROM t WHERE a > @x",
    ],
)
def test_refused(query: str) -> None:
    with pytest.raises(Unsupported):
        lift_tsql(query, SCHEMAS)


def test_a_construct_without_a_fact_names_the_epic() -> None:
    with pytest.raises(Unsupported, match="3016"):
        lift_tsql("SELECT a FROM t ORDER BY a", SCHEMAS)


def test_the_reading_is_the_reference_s_only() -> None:
    """C4: the Warehouse has no Lean profile, so `semantics="fabric"` is
    refused, here and through `sverify.sql`."""
    with pytest.raises(ValueError, match="portable"):
        lift_tsql("SELECT a FROM t", SCHEMAS, "fabric")
    with pytest.raises(ValueError, match="no checker profile"):
        sv_sql("SELECT a FROM t", dialect="tsql", semantics="fabric")


def test_the_plugin_reads_tsql() -> None:
    """The plugin `fabric` brings the `tsql` front end and no profile, and a
    report names the collation the reading assumes."""
    plugin, front = sql_front_end("tsql")
    assert plugin is PLUGIN and plugin.engine == "fabric" and not plugin.verifiable
    assert front.lift is lift_tsql and "Latin1_General_100_BIN2_UTF8" in ASSUMES
    assert tsql().issue == 3016
