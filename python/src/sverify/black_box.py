"""Black-box functions (#325): DuckDB functions the checker treats as opaque.

Internal: not part of sverify's public API.

The table is `engines/duckdb/Sverify/DuckDB/Boxes.lean`'s; this module mirrors it for the
lift (`sverify.sql_lift.blackbox`) and the SQL writers
(`sverify.sql.core.black_box`), and adds what Lean does not need: the SQL
DuckDB computes each function with. `tests/test_black_box.py` checks that the
two tables agree (`substrait-check --black-boxes`).

A row gives a function's name (DuckDB's, and the Substrait extension
function's, under `URN`), its argument and result types, how it treats NULL,
whether it may raise, and its laws: properties of the result the contract
checker uses, which hold of the model by construction and are checked on
random data against DuckDB.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Literal

from sverify._unsupported import OPEN_COVERAGE, not_yet

#: Where #806 is: the black boxes of a string's casts.
ISSUE_806 = "see #806, https://github.com/AlexanderNenninger/substrait-lean/issues/806"

#: The URN of sverify's black-box functions (`BlackBox.blackBoxUrn`).
URN = "extension:io.sverify:black_box"

Ty = Literal[
    "int", "double", "str", "bool", "date", "timestamp", "atom", "doubles", "ints", "strs", "any"
]
"""`atom` is an integer, string or boolean (`BlackBox.Ty.atom`); `doubles`,
`ints` and `strs` are lists of doubles, integers and strings."""

#: The code of `1.0` (`BlackBox.codeOne`).
CODE_ONE = 2 * 2**1074 + 1

#: A law of the result: `("non_null",)`, `("at_least", k)` or `("at_most", k)`.
#: Bounds of a double are on its code (`core/Sverify/Core/Float.lean`): `0` is
#: `+0.0`.
Law = tuple[str] | tuple[str, int]


@dataclass(frozen=True)
class BlackBox:
    """A row of the table (`BlackBox.Scalar`, `BlackBox.Aggregate`)."""

    name: str
    kind: Literal["scalar", "aggregate"]
    args: tuple[Ty, ...]
    result: Ty
    duckdb: str
    """DuckDB's SQL, with `{0}`, `{1}`, … for the arguments (an aggregate's
    one argument is the column of its values)."""
    strict: bool = True
    """NULL in, NULL out (a scalar's)."""
    raises: bool = False
    """May raise, on some non-NULL arguments (a scalar's) or some values (an
    aggregate's)."""
    laws: tuple[Law, ...] = ()
    empty: float | int | str | bool | None = None
    """An aggregate's result without values (NULLs are skipped)."""


#: The table, in `engines/duckdb/Sverify/DuckDB/Boxes.lean`'s order (scalars, then
#: aggregates): each row's anchor is 700 plus its index.
TABLE: tuple[BlackBox, ...] = (
    BlackBox("base64", "scalar", ("str",), "str", "base64(encode({0}))", laws=(("non_null",),)),
    BlackBox(
        "printf",
        "scalar",
        ("str", "atom"),
        "str",
        "printf({0}, {1})",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox(
        "format",
        "scalar",
        ("str", "atom"),
        "str",
        "format({0}, {1})",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox(
        "octet_length",
        "scalar",
        ("str",),
        "int",
        "octet_length(encode({0}))",
        laws=(("non_null",), ("at_least", 0)),
    ),
    BlackBox(
        "strlen", "scalar", ("str",), "int", "strlen({0})", laws=(("non_null",), ("at_least", 0))
    ),
    BlackBox("signbit", "scalar", ("double",), "bool", "signbit({0})", laws=(("non_null",),)),
    BlackBox(
        "yearweek",
        "scalar",
        ("date",),
        "int",
        # NULL where DuckDB 2.0.0 raises (`BlackBox.yearweekMin`, DD-20). DD-20 is fixed
        # in 2.0.1: the guard goes when the DuckDB floor becomes 2.0.1 (D70).
        "(CASE WHEN {0} >= DATE '5877641-01-04 (BC)' THEN yearweek({0}) END)",
        laws=(("at_least", -587764053), ("at_most", 588158053)),
    ),
    # The vector functions of lists of doubles (#327); `array_*` are the same
    # functions (`sql_lift.blackbox`).
    BlackBox(
        "list_cosine_similarity",
        "scalar",
        ("doubles", "doubles"),
        "double",
        "list_cosine_similarity({0}, {1})",
        raises=True,
        laws=(("at_least", -CODE_ONE),),
    ),
    BlackBox(
        "list_cosine_distance",
        "scalar",
        ("doubles", "doubles"),
        "double",
        "list_cosine_distance({0}, {1})",
        raises=True,
        laws=(("at_least", 0),),
    ),
    BlackBox(
        "list_distance",
        "scalar",
        ("doubles", "doubles"),
        "double",
        "list_distance({0}, {1})",
        raises=True,
        laws=(("non_null",), ("at_least", 0)),
    ),
    BlackBox(
        "list_inner_product",
        "scalar",
        ("doubles", "doubles"),
        "double",
        "list_inner_product({0}, {1})",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox(
        "list_negative_inner_product",
        "scalar",
        ("doubles", "doubles"),
        "double",
        "list_negative_inner_product({0}, {1})",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox(
        "array_cross_product",
        "scalar",
        ("doubles", "doubles"),
        "doubles",
        # DuckDB's is a DOUBLE[3]; the model's a list.
        "CAST(array_cross_product({0}, {1}) AS DOUBLE[])",
        raises=True,
        laws=(("non_null",),),
    ),
    # Of a BIGINT only: DuckDB counts the bits of the argument's width.
    BlackBox(
        "bit_count",
        "scalar",
        ("int",),
        "int",
        "bit_count({0})",
        laws=(("non_null",), ("at_least", 0), ("at_most", 64)),
    ),
    # A BIGINT, which raises past its range: DuckDB's own is a HUGEINT. The
    # raise is sverify's tagged check, as a written cast's (`narrow`), on the
    # sum bound once per row.
    BlackBox(
        "list_sum",
        "scalar",
        ("ints",),
        "int",
        "list_transform([list_sum({0})], lambda s: CASE"
        " WHEN s NOT BETWEEN -9223372036854775808 AND 9223372036854775807"
        " THEN CAST(error(concat('sverify: list_sum out of range: ',"
        " CAST(s AS VARCHAR))) AS BIGINT)"
        " ELSE CAST(s AS BIGINT) END)[1]",
        raises=True,
    ),
    # The pieces of `s` between the occurrences of `sep` (#808); `[s]` for a
    # NULL `sep`, so not strict.
    BlackBox(
        "string_split",
        "scalar",
        ("str", "str"),
        "strs",
        "string_split({0}, {1})",
        strict=False,
        laws=(("non_null",),),
    ),
    # `CAST` and `TRY_CAST` of a string (#806): DuckDB's rules
    # (`duckdb-cast-varchar`); `CAST` raises where `TRY_CAST` is NULL.
    BlackBox(
        "varchar_bigint",
        "scalar",
        ("str",),
        "int",
        "CAST({0} AS BIGINT)",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox("try_varchar_bigint", "scalar", ("str",), "int", "TRY_CAST({0} AS BIGINT)"),
    BlackBox(
        "varchar_double",
        "scalar",
        ("str",),
        "double",
        "CAST({0} AS DOUBLE)",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox("try_varchar_double", "scalar", ("str",), "double", "TRY_CAST({0} AS DOUBLE)"),
    BlackBox(
        "varchar_boolean",
        "scalar",
        ("str",),
        "bool",
        "CAST({0} AS BOOLEAN)",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox("try_varchar_boolean", "scalar", ("str",), "bool", "TRY_CAST({0} AS BOOLEAN)"),
    BlackBox(
        "varchar_date",
        "scalar",
        ("str",),
        "date",
        "CAST({0} AS DATE)",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox("try_varchar_date", "scalar", ("str",), "date", "TRY_CAST({0} AS DATE)"),
    BlackBox(
        "varchar_timestamp",
        "scalar",
        ("str",),
        "timestamp",
        "CAST({0} AS TIMESTAMP)",
        raises=True,
        laws=(("non_null",),),
    ),
    BlackBox(
        "try_varchar_timestamp", "scalar", ("str",), "timestamp", "TRY_CAST({0} AS TIMESTAMP)"
    ),
    BlackBox(
        "entropy",
        "aggregate",
        ("any",),
        "double",
        "entropy({0})",
        laws=(("non_null",), ("at_least", 0)),
        empty=0.0,
    ),
    # The statistical aggregates of doubles (#326); integers are converted.
    BlackBox("product", "aggregate", ("double",), "double", "product({0})", laws=(("non_null",),)),
    BlackBox(
        "kahan_sum", "aggregate", ("double",), "double", "kahan_sum({0})", laws=(("non_null",),)
    ),
    BlackBox("favg", "aggregate", ("double",), "double", "favg({0})", laws=(("non_null",),)),
    BlackBox(
        "sem", "aggregate", ("double",), "double", "sem({0})", laws=(("non_null",), ("at_least", 0))
    ),
    BlackBox(
        "mad", "aggregate", ("double",), "double", "mad({0})", laws=(("non_null",), ("at_least", 0))
    ),
    BlackBox("kurtosis", "aggregate", ("double",), "double", "kurtosis({0})", raises=True),
    BlackBox("kurtosis_pop", "aggregate", ("double",), "double", "kurtosis_pop({0})", raises=True),
    BlackBox("skewness", "aggregate", ("double",), "double", "skewness({0})", raises=True),
)

SCALARS: dict[str, BlackBox] = {b.name: b for b in TABLE if b.kind == "scalar"}
AGGREGATES: dict[str, BlackBox] = {b.name: b for b in TABLE if b.kind == "aggregate"}
NAMES = frozenset(SCALARS) | frozenset(AGGREGATES)


#: Why Polars and Spark refuse a cast of a string column, `CAST` and `TRY_CAST` (ruling 373,
#: #806): the core has no semantics of parsing, so the cast is DuckDB's black box, and an
#: engine that parses by its own rules (whitespace, signs, separators, special values, date
#: formats) would change values at the edges.
_CAST_RULE = "parses by DuckDB's rules (#806), which {engine} does not share"


def refusal(name: str, engine: str) -> str:
    """Why `engine` refuses the black box `name`: only DuckDB has them yet; the casts of a
    string are refused by design (ruling 373) on every engine but DuckDB."""
    if _is_string_cast(name) and not_yet(engine) == OPEN_COVERAGE:
        return (
            f"a cast of a string column (the black box {name}) "
            + _CAST_RULE.format(engine=engine.capitalize())
            + f"; it runs on DuckDB: run it with engine='duckdb' (ruling 373, {ISSUE_806})"
        )
    return (
        f"the black box {name} is not yet supported on {engine}; "
        f"run it with engine='duckdb' ({not_yet(engine)})"
    )


def _is_string_cast(name: str) -> bool:
    return name.removeprefix("try_").startswith("varchar_")
