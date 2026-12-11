"""Spark's SQL as sverify's lift reads it (#866): its `Surface` and the
profile its own semantics is, and the front end `sverify_spark.PLUGIN`
registers. The lift itself is shared (`sverify.sql_lift`), and reading needs
no JVM: this module imports no `pyspark`.

A query means what Spark 4.3 computes under every setting of the Spark
profile (`SETTINGS`), ANSI mode among them (D73). The lift reads a construct
only where a Spark fact states what Spark computes for it (`RULES`, ruling
288 H1), over integers, booleans and strings (`values`); everything else is
refused, naming #866. Doubles it reads in comparisons, `min`, `max` and keys,
where Spark computes the reference's value (spark-nan-equality, spark-nan-order,
spark-zero-order), and in arithmetic, `CAST(DOUBLE AS BIGINT)`, `sum` and `avg`,
through Spark's generated Lean tables (`substrait-check --lift-table`): under
semantics `"spark"` each entry is proved to mean what `Profile.spark` computes
(`SparkFn` in `engines/spark/Sverify/Spark/SQL.lean`); under `"portable"` what
the reference computes, which is Spark's value wherever the reference gives one
(`liftSparkReference_refines_spark`, D54).
Decimals it reads as columns, in `sum` and in a `CAST` to a decimal that keeps
the scale or widens it, where Spark computes the reference's value
(spark-sum-decimal, spark-cast-decimal).
The hand rules are tested Python:
their outside evidence is the replay of Spark's golden files (#2615).
"""

from __future__ import annotations

import collections
import functools
import itertools
from collections.abc import Mapping, Sequence
from typing import Any

import ibis.expr.datatypes as dt
import sqlglot.expressions as sge
from ibis.backends.sql.datatypes import PySparkType

from sverify import _decimals
from sverify.plan_json import SqlUnsupported
from sverify.sql_lift import IS_PREDICATES, Lifted, Profile, Surface, generated_elementary, lift

#: The `Profile` fields the lift reads from `Profile.spark`, by the (group,
#: option) of their row in `substrait-check --options`'s `choices.spark`.
PROFILE_OPTIONS: Mapping[str, tuple[str | None, str]] = {
    "overflow": (None, "overflow"),
    "on_division_by_zero": (None, "on_division_by_zero"),
    "min_mod_neg_one": (None, "min_mod_neg_one"),
    "float_division_by_zero": ("fp.div", "on_division_by_zero"),
}


@functools.cache
def spark_profile() -> Profile:
    """What Spark's functions do, as the lift reads them: `Profile.spark`'s
    one choice for each field of `PROFILE_OPTIONS`, read from the checker
    (ruling 288 H4). The other fields keep the reference's value and no rule
    that reads them is in `RULES`, since Spark's choice there is not one value
    (`domain_error`, `log_zero`, `corr_degenerate`).

    Raises:
        ValueError: The checker gives no single value for one of them.
    """
    from sverify.routes import _options_json

    rows = {(r["group"], r["option"]): r["choice"] for r in _options_json()["choices"]["spark"]}
    values = {}
    for name, (group, option) in PROFILE_OPTIONS.items():
        choice = rows.get((group, option)) or rows[(None, option)]
        found = choice.get("behaviours", [])
        if len(found) != 1:
            raise ValueError(f"Profile.spark's {option} ({group}) is not one value: {choice}")
        values[name] = found[0]
    return Profile("spark", **values)


#: The elementary functions of a double, by SQLGlot node class (`Log` holds `log10` and `log2`).
ELEMENTARY = ("Sqrt", "Exp", "Ln", "Log", "Sin", "Cos", "Tan", "Asin", "Acos", "Atan")

#: The constructs the lift reads in Spark's SQL, by SQLGlot node class, each
#: with the Spark fact (`engines/spark/facts/`) that states what Spark computes.
RULES: Mapping[str, str] = {
    # Relations
    "Where": "spark-kleene",
    "Having": "spark-kleene",
    "Group": "spark-null-keys",
    "Join": "spark-null-keys",
    "Order": "spark-null-order",
    "Ordered": "spark-null-order",
    "Limit": "spark-sort-stability",
    "Distinct": "spark-set-operations",
    "Union": "spark-set-operations",
    "Intersect": "spark-set-operations",
    "Except": "spark-set-operations",
    # Values
    "Literal": "spark-literal-types",
    "Null": "spark-literal-types",
    "Boolean": "spark-literal-types",
    # Logic and comparisons
    "And": "spark-kleene",
    "Or": "spark-kleene",
    "Not": "spark-kleene",
    "In": "spark-kleene",
    "Is": "spark-is-null",
    "EQ": "spark-nan-equality",
    "NEQ": "spark-nan-equality",
    "NullSafeEQ": "spark-null-keys",
    "NullSafeNEQ": "spark-null-keys",
    "LT": "spark-nan-order",
    "LTE": "spark-nan-order",
    "GT": "spark-nan-order",
    "GTE": "spark-nan-order",
    "Case": "spark-exec-evaluation-order",
    "If": "spark-exec-evaluation-order",
    "Coalesce": "spark-implicit-casts",
    # Integers; of doubles, the generated table's (spark-double-arith,
    # spark-double-modulus)
    "Add": "spark-int-arith",
    "Sub": "spark-int-arith",
    "Mul": "spark-int-arith",
    "Neg": "spark-int-arith",
    "Mod": "spark-int-modulus",
    "Abs": "spark-int-abs",
    # The generated table's `/` of integers (spark-int-divide) or doubles
    # (spark-double-divide)
    "Div": "spark-int-divide",
    # The generated table's `CAST(DOUBLE AS BIGINT)` (ruling 304), read as ANSI's
    # `CAST` (`_ansi_cast`); to a decimal, spark-cast-decimal (`_decimal_cast`)
    "Cast": "spark-cast-double-to-int",
    # The generated table's `name(DOUBLE)` (`TRANSLATIONS`): Spark's own domain
    # behaviour (spark-math-domain), each entry with its guard. `power` lifts under
    # `"portable"` only (ruling 389); `log10` and `log2` are SQLGlot's `Log` of a base.
    **dict.fromkeys(
        (*ELEMENTARY, "Pow"),
        "spark-math-domain",
    ),
    # Strings
    "DPipe": "spark-concat",
    # Aggregates
    # `count(x)` skips NULLs and is 0 on no rows (spark-sum-int, second note).
    "Count": "spark-sum-int",
    # The generated table's `sum` and `avg` of doubles and `avg` of integers (ruling 304);
    # `sum` of a decimal, spark-sum-decimal
    "Sum": "spark-sum-double",
    "Avg": "spark-avg-double",
    "Min": "spark-nan-order",
    "Max": "spark-nan-order",
}

#: The node classes with no meaning of their own: names, aliases, the clauses
#: that hold the others, parentheses, `*`, CTEs (inlined) and a `CAST`'s type
#: and its parameters (the cast's signature is checked in `values`).
SYNTAX = frozenset(
    {
        "Select",
        "From",
        "Table",
        "TableAlias",
        "Alias",
        "Identifier",
        "Column",
        "Star",
        "Paren",
        "With",
        "CTE",
        "DataType",
        "DataTypeParam",
    }
)


#: The predicates Spark binds looser than a comparison: all of its grammar's
#: (`predicate`), which apply to the whole comparison on their left, so
#: `a = b IN (x)` is `(a = b) IN (x)` (SG-14).
LOOSE = IS_PREDICATES | {"In", "Between", "Like", "ILike", "RegexpLike"}


def _ansi_cast(tree: Any) -> Any:
    """Read Spark's `CAST` as ANSI's: SQLGlot's Spark dialect parses it as
    `TryCast` (Spark's legacy reading), where under `SPARK_CONF`'s ANSI mode it
    raises (spark-cast-double-to-int). A written `TRY_CAST` (`safe`) stays a
    `TryCast`, which the lift does not read."""
    for node in list(tree.find_all(sge.TryCast)):
        if not node.args.get("safe"):
            node.replace(sge.Cast(**node.args))
    return tree


def _count_of_nothing(tree: Any) -> Any:
    """Refuse `count()`: Spark 4.3 counts no argument as 0 (the golden file
    `count.sql.out` L127), where the lift reads it as `count(*)`."""
    for node in tree.find_all(sge.Count):
        if node.this is None and not node.expressions:
            raise SqlUnsupported(
                "count() of no argument is 0 in Spark; write count(*) for the rows",
                issue=866,
                construct="function count",
            )
    return tree


def _literal_sort_names(tree: Any) -> Any:
    """Read ``ORDER BY `1` `` beside `SELECT 1` as Spark does: a sort key's name
    binds to the output column of that name first, and Spark names an integer
    literal's column by its digits (the golden file `order-by-alias.sql.out`).
    The shared lift binds a name to a written alias or a column only, as DuckDB
    does, which rejects `ORDER BY "1"`; here the key becomes its output's
    ordinal. A name two outputs share stays as written: Spark raises on it as
    ambiguous, and the lift refuses it."""
    for select in tree.find_all(sge.Select):
        if (order := select.args.get("order")) is None:
            continue
        named = collections.Counter(e.alias_or_name for e in select.expressions)
        digits = {
            e.this: i
            for i, e in enumerate(select.expressions, 1)
            if isinstance(e, sge.Literal) and not e.is_string and e.this.isdigit()
        }
        for o in order.expressions:
            key = o.this
            bare = isinstance(key, sge.Column) and not key.table
            if bare and key.name in digits and named[key.name] == 1:
                key.replace(sge.Literal.number(digits[key.name]))
    return tree


#: Spark's one level of comparisons, left to right (sql-ref-operators.md),
#: that SQLGlot reads as two: equality below order (SG-18).
_EQUALITY = (sge.EQ, sge.NEQ)
_ORDER = (sge.LT, sge.LTE, sge.GT, sge.GTE)


def _comparison_chain(tree: Any) -> Any:
    """Refuse `a = b < c` and `a <> b < c`: Spark reads them left to right,
    `(a = b) < c`, where SQLGlot reads `a = (b < c)` (SG-18). `a < b = c` both
    read as `(a < b) = c`, and parentheses decide it either way."""
    for node in tree.find_all(*_EQUALITY):
        if isinstance(node.expression, _ORDER):
            raise SqlUnsupported(
                f"{node.sql('spark')} chains = or <> with an order comparison, which Spark "
                "reads left to right and SQLGlot does not (SG-18)",
                hint="put the comparison you mean first in parentheses",
                construct="COMPARISON",
            )
    return tree


#: Tokens that end an operand: a `+` after any other is a unary plus.
_OPERAND_ENDS = frozenset(
    {"NUMBER", "STRING", "VAR", "IDENTIFIER", "R_PAREN", "R_BRACKET", "NULL", "TRUE", "FALSE"}
)


def _check_unary_plus(query: str, tokens: Sequence[Any]) -> None:
    """Refuse a unary `+`: SQLGlot drops it (SG-12), where Spark reads
    `+ '1'` as the double 1.0 (the golden file `promoteStrings.sql.out`
    L3838)."""
    prev = None
    for t in tokens:
        if t.token_type.name == "PLUS" and (
            prev is None or prev.token_type.name not in _OPERAND_ENDS
        ):
            raise SqlUnsupported(
                "a unary + is not read in Spark SQL: SQLGlot drops it, where Spark casts a "
                "string under it to a double (SG-12)",
                hint="write the value without the +, or CAST it to the type you mean",
                construct="unary +",
            )
        prev = t


def _check_two_argument_log(query: str, tokens: Sequence[Any]) -> None:
    """Refuse `LOG(base, x)`: SQLGlot reads it, and `log10(x)` and `log2(x)`, as the one
    node `Log(base, x)`, where Spark computes `log10` by `StrictMath.log10` and `log(b, x)` as
    `log(x) / log(b)` (spark-math-domain). The lift reads `log10` and `log2`, and cannot tell
    the written two-argument form from them after parsing."""
    for i, (t, after) in enumerate(itertools.pairwise(tokens)):
        if t.text.upper() != "LOG" or after.token_type.name != "L_PAREN":
            continue
        depth = 0
        for u in tokens[i + 1 :]:
            depth += {"L_PAREN": 1, "R_PAREN": -1}.get(u.token_type.name, 0)
            if depth == 0:
                break
            if depth == 1 and u.token_type.name == "COMMA":
                raise SqlUnsupported(
                    "a two-argument LOG(base, x) is not read in Spark SQL: Spark takes the "
                    "base first and computes log(x) / log(base), where log10(x) is its own "
                    "function, and SQLGlot gives both the same node",
                    hint="write log10(x), log2(x) or ln(x)",
                    issue=866,
                    construct="function log",
                )


#: Spark's own elementary functions and `power`, read in place of the shared rules,
#: which hold DuckDB's options.
TRANSLATIONS: Mapping[type, Any] = dict.fromkeys(
    (*(getattr(sge, n) for n in ELEMENTARY), sge.Pow), generated_elementary
)


def _plain(t: Any) -> bool:
    """`INT`, `BIGINT`, booleans and strings (and NULL). A narrower integer is
    refused: the lift types an integer literal beside one as DuckDB does
    (`TINYINT + 100` overflows at 127), where Spark widens the literal
    (spark-literal-types)."""
    return t.is_int32() or t.is_int64() or t.is_boolean() or t.is_string() or t.is_null()


#: The constructs that read or give a `DOUBLE`: the generated table's
#: arithmetic, `sum` and `avg`, a double literal (`1e0`, spark-literal-types)
#: and a column; `CAST` and the aggregates have their own signatures in
#: `values`. The comparisons, `min`, `max`, `count` and the keys of `GROUP BY`,
#: `DISTINCT` and the set operations (a join's are its `=`) are the reference's:
#: NaN equals NaN and is the largest double, and `-0.0` equals `0.0`, at a key
#: too (spark-nan-equality, spark-nan-order, spark-zero-order), and the elementary
#: functions and `power` (spark-math-domain). The others wait for #866's next
#: slices: the other casts, `IN` and the choices.
DOUBLES = frozenset(
    {
        *("Column", "Paren", "Alias", "Literal", "Add", "Sub", "Mul", "Div", "Mod"),
        *("EQ", "NEQ", "NullSafeEQ", "NullSafeNEQ", "LT", "LTE", "GT", "GTE"),
        *("Avg", "Sum", "Min", "Max", "Count"),
        *("Group", "Distinct", "Union", "Intersect", "Except"),
        *ELEMENTARY,
        "Pow",
    }
)

#: The constructs that read or give a `DECIMAL`: a column, `sum`
#: (spark-sum-decimal) and `CAST`, whose signatures are in `values`. Decimal
#: arithmetic, comparisons, keys, literals and `avg` wait for #866's next slice.
DECIMALS = frozenset({"Column", "Paren", "Alias", "Sum", "Cast"})

#: The widest decimal whose `sum` the lift reads. A partial sum past 38 digits
#: raises in Spark by the order of the rows, where the reference raises on the
#: total only; up to `DECIMAL(28, s)` a partial sum leaves its type only after
#: more than 10^10 values (spark-sum-decimal).
SUM_PRECISION = 28


def _decimal_cast(source: Any, target: Any) -> bool:
    """`CAST(x AS DECIMAL(p, s))` of a decimal or an integer that keeps the
    scale or widens it: Spark gives the value, and raises (ANSI) where it
    doesn't fit, as the reference does (spark-cast-decimal). A narrower scale
    rounds, which waits for #322."""
    if not target.is_decimal():
        return False
    return source.is_integer() or (source.is_decimal() and target.scale >= source.scale)


def values(construct: str, operands: Sequence[Any], result: Any) -> bool:
    """The signatures the lift reads Spark's SQL at: values of plain types
    (`_plain`), and doubles in the constructs of `DOUBLES` only. The generated
    table's `CAST(DOUBLE AS BIGINT)` and `CAST(BIGINT AS DOUBLE)`, `sum` of a
    `DOUBLE`, and `avg` of a `DOUBLE` or an integer (ruling 304); `sum` of an
    integer stays refused, since a partial sum of `BIGINT` raises in Spark
    (spark-sum-int). Decimals in the constructs of `DECIMALS`: a `sum` up to
    `SUM_PRECISION`, and a `CAST` that keeps or widens the scale (`_decimal_cast`)."""
    if construct == "Cast":
        if result.is_decimal():
            return all(_decimal_cast(t, result) for t in operands)
        if result.is_float64():
            # The generated table's `CAST(BIGINT AS DOUBLE)` (spark-bigint-to-double)
            return all(t.is_int64() for t in operands)
        return result.is_int64() and all(t.is_float64() for t in operands)
    if construct == "Sum":
        return all(
            t.is_float64() or (t.is_decimal() and t.precision <= SUM_PRECISION) for t in operands
        )
    if construct == "Avg":
        return all(t.is_float64() or t.is_integer() for t in operands)
    if any(t.is_float64() for t in [*operands, result]):
        return construct in DOUBLES
    if any(t.is_decimal() for t in [*operands, result]):
        return construct in DECIMALS
    return _plain(result)


def coerces(source: Any, target: Any) -> bool:
    """The conversions Spark makes where the text says none that the lift
    reads: an `INT` to a `BIGINT`, and an integer to a `DOUBLE`, by type
    precedence (spark-implicit-casts), to the nearest double
    (spark-bigint-to-double)."""
    widens = source.is_int32() and target.is_int64()
    return widens or (source.is_integer() and target.is_float64())


def orders(t: Any) -> bool:
    """The types whose order a Spark fact states, for `<`, `min`, `max` and
    sort keys: integers, and doubles, NaN the largest and the two zeros equal
    (spark-nan-order, spark-zero-order). Strings wait for spark-string-order
    (#2629), booleans for a fact of their own."""
    return t.is_integer() or t.is_float64()


@functools.cache
def spark_sql() -> Surface:
    """Spark's SQL as the lift reads it, with `spark_profile` as its own
    semantics."""
    return Surface(
        "spark",
        "Spark",
        spark_profile(),
        null_ordering="nulls_are_small",
        types=PySparkType,
        catalog="spark_catalog",
        db="default",
        generated={"spark": "spark", "portable": "spark-reference"},
        rules=RULES,
        syntax=SYNTAX,
        values=values,
        coerces=coerces,
        orders=orders,
        case_sensitive=True,
        loose=LOOSE,
        decimal_sum=_decimals.sum_of,
        rewrites=(_ansi_cast, _count_of_nothing, _comparison_chain, _literal_sort_names),
        translations=TRANSLATIONS,
        checks=(_check_unary_plus, _check_two_argument_log),
        # One value per query, fixed by the optimizer (spark-current-timestamp-per-query):
        # a `TIMESTAMP_LTZ` and a `DATE`.
        context={"now": dt.Timestamp(timezone="UTC"), "today": dt.date},
    )


def lift_spark(query: str, schemas: Mapping[str, Any], semantics: str = "spark") -> Lifted:
    """Spark's SQL `query` lifted to a plan over the Ibis schemas `schemas`
    (by table name), under the profile `semantics` names (`"spark"` or
    `"portable"`)."""
    return lift(query, schemas, semantics, surface=spark_sql())
