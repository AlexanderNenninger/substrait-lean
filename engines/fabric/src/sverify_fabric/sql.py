"""T-SQL as the Fabric Warehouse computes it, as sverify's lift reads it
(#3016, ruling F370): its `Surface`, its translations and the front end
`sverify_fabric.PLUGIN` registers. The lift itself is shared
(`sverify.sql_lift`).

The lift is a translation (D54): the plan's reference value is the value the
Warehouse computes, or the construct is refused, naming #3016. For each
construct in `RULES`, one of these holds, with the fact it names behind it:

* the reference already agrees, and the lift reads the construct as it is:
  `AND`, `OR`, `NOT`, `IS NULL`, `WHERE` and integer comparisons
  (fabric-kleene), `int` and `bigint` `+`, `-`, `*` and negation
  (fabric-int-arith), and integer `/` as the core's truncating divide
  (fabric-int-divide);
* a translation (`TRANSLATIONS`) writes the core expression equal to the
  Warehouse's value: string `=` and `<>` as `rtrim(a, ' ') = rtrim(b, ' ')`
  (fabric-string-pad, F370 K1), `bit = 0` and `bit = 1` as a boolean
  (fabric-bit, B1 to B3), and `%` with the Warehouse's raise at `MIN % -1`
  kept in the plan (fabric-int-modulus, F371 M1 and M2).

It reads under the reference only (`semantics="portable"`): the Warehouse has
no Lean profile, so `semantics="fabric"` is refused (F370 C4). A string
comparison reads the collation `Latin1_General_100_BIN2_UTF8`
(fabric-collation-default), which `ASSUMES` names in every report; a
`COLLATE` clause is refused. This is slice 1 of #3016: one `SELECT` over one
table, with bracketed and two-part names.
"""

from __future__ import annotations

import functools
from collections.abc import Mapping, Sequence
from typing import Any

import ibis.backends.sql.dialects  # noqa: F401  (registers the `mssql` dialect MSSQLType reads)
import ibis.expr.datatypes as dt
import sqlglot.expressions as sge
from ibis.backends.sql.datatypes import MSSQLType

from sverify.plan_json import SqlUnsupported, literal
from sverify.sql_lift import (
    IS_PREDICATES,
    PORTABLE,
    E,
    Lifted,
    Surface,
    _fn,
    lift,
    modulus,
)
from sverify.sql_lift import (
    RULES as SHARED,
)

#: The issue every refusal names.
ISSUE = 3016

#: The collation the reading assumes (fabric-collation-default), as reports
#: name it after the front end.
ASSUMES = "the Fabric Warehouse, collation Latin1_General_100_BIN2_UTF8"

#: The constructs the lift reads in T-SQL, by SQLGlot node class, each with
#: the Fabric fact (`engines/fabric/facts/`) that states what the Warehouse
#: computes for it. Each fact is confirmed on a Warehouse (F370 C3).
RULES: Mapping[str, str] = {
    # Conditions
    "Where": "fabric-kleene",
    "And": "fabric-kleene",
    "Or": "fabric-kleene",
    "Not": "fabric-kleene",
    "Is": "fabric-kleene",
    "Null": "fabric-kleene",
    "LT": "fabric-kleene",
    "LTE": "fabric-kleene",
    "GT": "fabric-kleene",
    "GTE": "fabric-kleene",
    # Translated: strings by their padded value, `bit` as a boolean
    # (fabric-bit), integers as they are (fabric-kleene)
    "EQ": "fabric-string-pad",
    "NEQ": "fabric-string-pad",
    # Integers
    "Literal": "fabric-int-arith",
    "Add": "fabric-int-arith",
    "Sub": "fabric-int-arith",
    "Mul": "fabric-int-arith",
    "Neg": "fabric-int-arith",
    "Div": "fabric-int-divide",
    "Mod": "fabric-int-modulus",
}

#: The node classes with no meaning of their own: names, aliases, the clauses
#: that hold the others, parentheses and `*`.
SYNTAX = frozenset(
    {"Select", "From", "Table", "TableAlias", "Alias", "Identifier", "Column", "Star", "Paren"}
)


def _cached(sub: Any) -> Any:
    """`sub`, reading each operand once: a translation that types its
    operands before it hands the node to the shared rule doesn't read them
    twice."""
    seen: dict[int, E] = {}

    def once(n: sge.Expression) -> E:
        if id(n) not in seen:
            seen[id(n)] = sub(n)
        return seen[id(n)]

    return once


def _bit_constant(node: sge.Expression) -> int | None:
    """The 0 or 1 an integer literal `node` is, else None."""
    while isinstance(node, sge.Paren):
        node = node.this
    if isinstance(node, sge.Literal) and node.is_int and node.this in ("0", "1"):
        return int(node.this)
    return None


def _rtrim(lf: Any, e: E) -> Any:
    """`rtrim(e, ' ')`: the value T-SQL compares, without the trailing U+0020
    it pads with."""
    return _fn("rtrim", [lf.to(e, dt.string).json, literal(" ", dt.string)], dt.string)


def _equality(lf: Any, node: sge.Expression, sub: Any, scope: Any) -> E:
    """`=` and `<>`, translated (F370):

    * of strings, the padded comparison `rtrim(a, ' ') = rtrim(b, ' ')`
      (fabric-string-pad, K1): only U+0020 pads, so it is exact;
    * of a `bit` read as a boolean and the literal 0 or 1, the boolean or its
      `NOT` (fabric-bit, B1 to B3); any other integer beside a `bit` is
      refused;
    * otherwise the shared comparison (fabric-kleene).
    """
    sub = _cached(sub)
    a, b = sub(node.this), sub(node.expression)
    ne = isinstance(node, sge.NEQ)
    if any(x.type.is_boolean() for x in (a, b)):
        for x, other in ((a, node.expression), (b, node.this)):
            if x.type.is_boolean() and (one := _bit_constant(other)) is not None:
                negate = ne == (one == 1)
                return E(_fn("not", [x.json], dt.boolean), dt.boolean) if negate else x
        if not all(x.type.is_boolean() or x.type.is_null() for x in (a, b)):
            raise SqlUnsupported(
                f"{node.sql('tsql')} compares a bit with a value other than 0 or 1, which "
                "is not read: the Warehouse converts any nonzero number to 1 (fabric-bit)",
                hint="compare the bit with 0 or 1",
                issue=ISSUE,
                construct="BIT",
            )
    if all(x.type.is_string() or x.type.is_null() for x in (a, b)) and not all(
        x.type.is_null() for x in (a, b)
    ):
        name = "not_equal" if ne else "equal"
        return E(_fn(name, [_rtrim(lf, a), _rtrim(lf, b)], dt.boolean), dt.boolean)
    return SHARED[type(node)](lf, node, sub, scope)


def _divide(lf: Any, node: sge.Div, sub: Any, scope: Any) -> E:
    """Integer `/`: the core's truncating divide, raising on a zero divisor and
    at `MIN / -1` (fabric-int-divide), the shared `//`."""
    sub = _cached(sub)
    a, b = sub(node.this), sub(node.expression)
    if not all(x.type.is_integer() or x.type.is_null() for x in (a, b)):
        raise SqlUnsupported(
            f"/ of {a.type} and {b.type} is not read in T-SQL yet: only integer / is",
            issue=ISSUE,
            construct="DIVISION",
        )
    whole = sge.IntDiv(this=node.this, expression=node.expression)
    return SHARED[sge.IntDiv](lf, whole, sub, scope)


def _modulus(lf: Any, node: sge.Mod, sub: Any, scope: Any) -> E:
    """Integer `%`: the reference's truncating remainder, with the Warehouse's
    raise at `MIN % -1` in the plan, where the reference gives 0
    (fabric-int-modulus, F371 M1 and M2)."""
    return modulus(lf, node, sub, scope, min_raises=True)


#: The T-SQL hand rules, read in place of the shared rules (F370 C1).
TRANSLATIONS: Mapping[type, Any] = {
    sge.EQ: _equality,
    sge.NEQ: _equality,
    sge.Div: _divide,
    sge.Mod: _modulus,
}


def _two_part_names(tree: Any) -> Any:
    """Refuse a three-part name: a table of another database (F370)."""
    for t in tree.find_all(sge.Table):
        if t.args.get("catalog"):
            raise SqlUnsupported(
                f"{t.sql('tsql')} names another database, which is not read: name the "
                "table by its schema and name",
                issue=ISSUE,
                construct="THREE-PART NAME",
            )
    return tree


#: The nodes that are conditions, and those that take conditions as operands.
_CONDITIONS = (sge.Predicate, sge.Connector, sge.Not)
_TAKES_CONDITIONS = (sge.Where, sge.Connector, sge.Not)


def _outer(node: sge.Expression) -> sge.Expr | None:
    """`node`'s parent, past parentheses."""
    parent = node.parent
    while isinstance(parent, sge.Paren):
        parent = parent.parent
    return parent


def _conditions_where_they_compile(tree: Any) -> Any:
    """Refuse a condition where T-SQL takes a value, and a value where it takes
    a condition. T-SQL has no boolean type (fabric-bit), and F370 B1 to B3
    read a `bit` as a boolean only beside 0, 1 or another `bit`, so the lift
    refuses `SELECT a < b`, `(a = b) = (c = d)` and `WHERE b` on a `bit`."""
    for node in tree.find_all(*_CONDITIONS):
        if not isinstance(_outer(node), _TAKES_CONDITIONS):
            raise SqlUnsupported(
                f"{node.sql('tsql')} is a condition where T-SQL takes a value: it has no "
                "boolean values",
                hint="select a bit column, or filter the rows with WHERE",
                issue=ISSUE,
                construct="CONDITION",
            )
    for node in tree.find_all(*_TAKES_CONDITIONS):
        for operand in (node.this, node.args.get("expression")):
            inner = operand
            while isinstance(inner, sge.Paren):
                inner = inner.this
            if inner is not None and not isinstance(inner, _CONDITIONS):
                raise SqlUnsupported(
                    f"{inner.sql('tsql')} is a value where T-SQL takes a condition",
                    hint="compare a bit with 1: WHERE b = 1",
                    issue=ISSUE,
                    construct="CONDITION",
                )
    return tree


#: The pass-through types: a column of each is read as the value it holds.
def _carried(t: Any) -> bool:
    return (
        t.is_integer()
        or t.is_string()
        or t.is_boolean()
        or t.is_decimal()
        or t.is_date()
        or t.is_timestamp()
        or t.is_null()
    )


#: The arithmetic the lift reads, of integers only.
_ARITHMETIC = frozenset({"Add", "Sub", "Mul", "Div", "Mod"})
_COMPARISONS = frozenset({"EQ", "NEQ", "LT", "LTE", "GT", "GTE"})


def values(construct: str, operands: Sequence[Any], result: Any) -> bool:
    """The signatures the lift reads T-SQL at.

    * A column, an alias or parentheses of any type the Warehouse maps
      (`_carried`), read as it is, and `IS [NOT] NULL` of one.
    * An integer literal within `int`'s range, a string literal and NULL: T-SQL
      types an integer constant past `int`'s range as a decimal
      (fabric-int-arith), and the lift as a `BIGINT`.
    * `+`, `-`, `*`, `/` and `%` of integers whose result is an `int` or a
      `bigint` (fabric-int-arith); a narrower result, the lift's typing of a
      literal or of a `smallint`, is refused. Negation at any width.
    * Comparisons of integers, and `=` and `<>` of strings and of booleans
      (`TRANSLATIONS`).
    """
    if construct in ("Column", "Alias", "Paren", "Is", "Not"):
        # `NOT` reads `x IS NOT NULL` of an `x` of any of them.
        return all(_carried(t) for t in [*operands, result])
    if construct == "Literal":
        return result.is_int8() or result.is_int16() or result.is_int32() or result.is_string()
    if construct == "Null":
        return True
    if construct in _ARITHMETIC:
        ints = all(t.is_integer() or t.is_null() for t in operands)
        return ints and (result.is_int32() or result.is_int64())
    if construct == "Neg":
        return result.is_integer()
    if construct in _COMPARISONS:
        if all(t.is_integer() or t.is_null() for t in operands):
            return True
        # `_equality` has read these: strings padded, and a boolean beside
        # another or beside the literal 0 or 1.
        strings = all(t.is_string() or t.is_null() for t in operands)
        bits = any(t.is_boolean() for t in operands)
        return construct in ("EQ", "NEQ") and (strings or bits)
    return all(t.is_boolean() or t.is_null() for t in [*operands, result])


def coerces(source: Any, target: Any) -> bool:
    """The conversions the Warehouse makes where the text says none that the
    lift reads: a narrower integer to a wider one, by type precedence
    (fabric-int-arith)."""
    return source.is_integer() and target.is_integer() and source.nbytes <= target.nbytes


def orders(t: Any) -> bool:
    """The types whose order a Fabric fact states: integers. String order waits
    for slice 3 (fabric-string-pad, F371 O4)."""
    return t.is_integer()


@functools.cache
def tsql() -> Surface:
    """T-SQL as the lift reads it, under the reference only (F370 C4)."""
    return Surface(
        "tsql",
        "Fabric Warehouse",
        PORTABLE,
        null_ordering="nulls_are_small",
        types=MSSQLType,
        catalog="warehouse",
        db="dbo",
        rules=RULES,
        syntax=SYNTAX,
        values=values,
        coerces=coerces,
        orders=orders,
        case_sensitive=True,
        loose=IS_PREDICATES,
        rewrites=(_two_part_names, _conditions_where_they_compile),
        translations=TRANSLATIONS,
        issue=ISSUE,
    )


def lift_tsql(query: str, schemas: Mapping[str, Any], semantics: str = "portable") -> Lifted:
    """T-SQL `query` lifted to a plan over the Ibis schemas `schemas` (by table
    name: `Reporting.OrderSummary`), whose reference value is what the Fabric
    Warehouse computes.

    Raises:
        Unsupported: The query reads a construct no Fabric fact covers yet,
            naming it and #3016.
        ValueError: `semantics` is not `"portable"`.
    """
    return lift(query, schemas, semantics, surface=tsql())
