"""The function table: one row per simple scalar function (strings, math,
bitwise), with its Substrait anchor, area and group, and what the SQL writer,
the SQL lift and the Ibis producer make of it (#544, wave 3).

The rows follow `docs/core-semantics.md`: a function's options are its
group's (`groups()`), each option is one of `options()`, and each profile
chooses among an option's behaviours (`choices()`). Lean's tables are the
source (D1, `core/Sverify/Core/Functions.lean` and `Options.lean`): the options,
groups and choices are read from the committed snapshot of the checker's
`--options` (`sverify._lean_tables`), and `tests/test_functions.py` checks the rows'
names, anchors and groups against `--functions` (#444).

Internal: not part of sverify's public API. It imports nothing of sverify's
but the snapshot's reader (`sverify._lean_tables`, which imports nothing), so
every layer can read it.
"""

from __future__ import annotations

import functools
from collections.abc import Mapping
from dataclasses import dataclass, field
from types import MappingProxyType
from typing import Literal

from sverify._lean_tables import export

# -- options and choices ------------------------------------------------------


@dataclass(frozen=True)
class Option:
    """A choice point: an option of Substrait's (`substrait` is its name in
    the YAML) or sverify's own (`None`), with the behaviours the core allows."""

    id: str
    substrait: str | None
    core: tuple[str, ...]
    extra: tuple[tuple[str, str], ...] = ()
    """Behaviours outside the YAML, each with the fact that records it."""


@dataclass(frozen=True)
class Choice:
    """A profile's choice for an option, Lean's `Choice`: `oneOf` the behaviours,
    `asked` (the plan's first preference among `behaviours`, `default` where it
    states none), `loose` (any of `behaviours`, the engine's own pick) or `any`
    (every behaviour the core allows)."""

    kind: Literal["oneOf", "asked", "loose", "any"]
    behaviours: tuple[str, ...] = ()
    default: tuple[str, ...] | None = None


@functools.cache
def options() -> Mapping[str, Option]:
    """Lean's options (`docs/core-semantics.md`, "The option catalogue"), by id."""
    return MappingProxyType(
        {
            o["id"]: Option(
                o["id"], o["substrait"], tuple(o["core"]), tuple(tuple(e) for e in o["extra"])
            )
            for o in export("options")["options"]
        }
    )


@functools.cache
def groups() -> Mapping[str, tuple[str, ...]]:
    """Each group's options, in the order the design lists them."""
    return MappingProxyType({g: tuple(os) for g, os in export("options")["groups"].items()})


@functools.cache
def choices() -> Mapping[str, Mapping[tuple[str | None, str], Choice]]:
    """Each profile's choice, by (group, option); a `None` group is every group's."""
    return MappingProxyType(
        {
            profile: MappingProxyType(
                {
                    (r["group"], r["option"]): Choice(
                        r["choice"]["kind"],
                        tuple(r["choice"].get("behaviours", ())),
                        tuple(r["choice"]["default"]) if "default" in r["choice"] else None,
                    )
                    for r in rows
                }
            )
            for profile, rows in export("options")["choices"].items()
        }
    )


def choice(profile: str, group: str, option: str) -> Choice:
    """`profile`'s choice for `option` in `group`: the group's own row, else
    the option's (`ProfileTable.choice?`)."""
    rows = choices()[profile]
    return rows.get((group, option)) or rows[(None, option)]


# -- functions ------------------------------------------------------------------


@dataclass(frozen=True)
class No:
    """A dialect that does not write the function, and why."""

    reason: str


#: The SQL writer's kinds of results that are not booleans (`UN_KINDS`).
FixedKind = Literal["int", "float", "str", "time", "instant", "date", "tod"]
#: A function's arguments and result, as the SQL writer's kinds.
ArgKind = Literal["str", "int", "float"]
ResultKind = Literal["str", "int", "float", "bool"]


@dataclass(frozen=True)
class Fn:
    name: str
    """Substrait's name, as `Functions.lean` declares it."""
    anchor: int
    area: Literal["core", "strings"]
    group: str
    args: tuple[ArgKind, ...] = ()
    """The kinds of its arguments where the table's rules read them."""
    result: ResultKind = "bool"
    op: str = ""
    """The SQL writer's `Un.op` or `Bin.op` ("" for none)."""
    node: Literal["Un", "Bin"] | None = None
    """`Un` or `Bin`; by default `Un` for one argument and `Bin` for two."""
    param: bool = False
    """The writer's operation carries the name in its `param` (`fmath`, `bit`)."""
    call: bool = True
    """`mkCall` makes the operation of the arguments as they are."""
    expr: bool = False
    """The writer writes `sql` of its operands (`_Writer.table_expr`)."""
    label: str = ""
    """What its error messages call it; the name by default."""
    ascii: str = ""
    """Engines agree on ASCII text only: what the guard's error calls it."""
    case: Literal["upper", "lower"] | None = None
    """Engines agree off a raise set of scalars (`_case_tables`, D51): whose."""
    sql: Mapping[str, str | No] = field(default_factory=dict)
    """The SQL by dialect name, `""` for every other, with `{0}`, `{1}` for
    the operands; a dialect with neither refuses (`Dialect.refused`)."""
    aliases: tuple[str, ...] = ()
    """Other names `mkCall` reads."""
    lift: tuple[str, ...] = ()
    """SQLGlot's nodes that the lift reads as this function, by the area's rule."""
    ibis: tuple[str, ...] = ()
    """Ibis's operations that the producer writes as this function, by the area's rule."""

    @property
    def options(self) -> tuple[str, ...]:
        return groups()[self.group]

    @property
    def what(self) -> str:
        return self.label or self.name

    @property
    def un(self) -> bool:
        return self.node == "Un" if self.node else len(self.args) == 1


def _libm(name: str) -> dict[str, str | No]:
    """An elementary function of a double: C's `libm` on DuckDB and Polars, Java's on
    Spark, within the ulps its `fp.elem` and `fp.log` rows state (spark-elem-rounding)."""
    return {
        "": f"{name.upper()}({{0}})",
        "snowflake": No(
            f"Snowflake's {name.upper()} is not documented to be C's libm, "
            "which the Lean model uses"
        ),
    }


def _fp(name: str, anchor: int, group: str, lift: str, ibis: str) -> Fn:
    return Fn(name, anchor, "core", group, ("float",), "float", "fmath", param=True,
              sql=_libm(name), lift=(lift,) if lift else (), ibis=(ibis,))  # fmt: skip


def _bit(name: str, anchor: int, ibis: str, duckdb: str, spark: str, snowflake: str) -> Fn:
    # The count of a shift is in 0–63, bits shifted out are lost (`BitOp`).
    shift = "shift" in name
    return Fn(name, anchor, "core", "int.shift" if shift else "int.bit", ("int", "int"), "int",
              "bit", param=True, ibis=(ibis,), sql={
                  "duckdb": duckdb or No(f"DuckDB's {name} is its lowering's (`Dialect.lowered`)"),
                  "spark": spark,
                  "snowflake": snowflake or No(f"Snowflake's bit shifts are not 64-bit ({name})"),
              })  # fmt: skip


def _str(name: str, anchor: int, group: str, args: int, result: ResultKind, op: str = "",
         **kw: object) -> Fn:  # fmt: skip
    return Fn(name, anchor, "strings", group, ("str",) * args, result, op or name, **kw)  # type: ignore[arg-type]


#: The rows, in `Functions.lean`'s order within each area.
FUNCTIONS: tuple[Fn, ...] = (
    # Elementary functions of doubles (`FMath`, `core/Sverify/Core/Numeric.lean`).
    _fp("sqrt", 100, "fp.elem", "Sqrt", "Sqrt"),
    _fp("exp", 101, "fp.elem", "Exp", "Exp"),
    _fp("ln", 102, "fp.log", "Ln", "Ln"),
    _fp("log10", 103, "fp.log", "", "Log10"),
    _fp("log2", 104, "fp.log", "", "Log2"),
    _fp("sin", 105, "fp.elem", "Sin", "Sin"),
    _fp("cos", 106, "fp.elem", "Cos", "Cos"),
    _fp("tan", 107, "fp.elem", "Tan", "Tan"),
    _fp("asin", 108, "fp.elem", "Asin", "Asin"),
    _fp("acos", 109, "fp.elem", "Acos", "Acos"),
    _fp("atan", 110, "fp.elem", "Atan", "Atan"),
    Fn("atan2", 111, "core", "fp.atan2", ("float", "float"), "float", "fatan2", ibis=("Atan2",),
       sql={"": "ATAN2({0}, {1})",
            "spark": No("Spark's ATAN2 is Java's StrictMath, not the C libm the Lean model uses"),
            "snowflake": No("Snowflake's ATAN2 is not documented to be C's libm")}),
    # `ln x / ln b` (`Dialect.float_logb`).
    Fn("logb", 112, "core", "fp.log", ("float", "float"), "float", "flogb"),
    # Bitwise operations of 64-bit integers, in two's complement (`BitOp`).
    _bit("bitwise_and", 113, "BitwiseAnd", "({0} & {1})", "({0} & {1})", "BITAND({0}, {1})"),
    _bit("bitwise_or", 114, "BitwiseOr", "({0} | {1})", "({0} | {1})", "BITOR({0}, {1})"),
    _bit("bitwise_xor", 115, "BitwiseXor", "xor({0}, {1})", "({0} ^ {1})", "BITXOR({0}, {1})"),
    # DuckDB's `<<` is its lowering's: it raises where bits are shifted out.
    _bit("bitwise_shift_left", 116, "BitwiseLeftShift", "",
         "shiftleft({0}, CAST({1} AS INT))", ""),
    _bit("bitwise_shift_right", 117, "BitwiseRightShift", "({0} >> {1})",
         "shiftright({0}, CAST({1} AS INT))", ""),
    # Strings (`core/Sverify/Core/Text.lean`): characters are Unicode scalar values.
    # Upper and lower case map each scalar as DuckDB, Polars and Spark agree, and raise on the
    # scalars they map differently (`'ß'`, D51).
    _str("upper", 20, "str.case", 1, "str", expr=True, case="upper",
         sql={"": "UPPER({0})", "spark": "collate(upper(collate({0}, 'UNICODE')), 'UTF8_BINARY')"},
         lift=("Upper",), ibis=("Uppercase",)),
    _str("lower", 21, "str.case", 1, "str", expr=True, case="lower",
         sql={"": "LOWER({0})", "spark": "collate(lower(collate({0}, 'UNICODE')), 'UTF8_BINARY')"},
         lift=("Lower",), ibis=("Lowercase",)),
    _str("character_length", 22, "str.plain", 1, "int", "length", expr=True, label="length",
         aliases=("char_length", "length"), ibis=("StringLength",),
         sql={"": "CHAR_LENGTH({0})", "duckdb": "length({0})", "spark": "length({0})",
              "snowflake": "LENGTH({0})"}),
    _str("regexp_match", 23, "str.ascii", 1, "int", "regex_match", call=False),
    # NULL if either is.
    _str("str_concat", 27, "str.concat", 2, "str", "concat", expr=True, label="||",
         sql={"": "({0} || {1})"}, lift=("DPipe",)),
    # The 1-based position of the first `t` in `s`, 0 if none, 1 for ''.
    _str("strpos", 28, "str.match", 2, "int", expr=True,
         sql={"": "POSITION({1} IN {0})", "duckdb": "strpos({0}, {1})",
              "spark": "locate({1}, {0})",
              # Snowflake's POSITION is 1 for an empty needle and NULL with a NULL
              # (Snowflake behaviour recorded privately).
              }),
    _str("starts_with", 29, "str.match", 2, "bool", expr=True, lift=("StartsWith",),
         ibis=("StartsWith",),
         sql={"": "starts_with({0}, {1})", "spark": "startswith({0}, {1})",
              "snowflake": "STARTSWITH({0}, {1})"}),
    _str("ends_with", 30, "str.match", 2, "bool", expr=True, lift=("EndsWith",),
         ibis=("EndsWith",),
         sql={"": "ends_with({0}, {1})", "duckdb": "suffix({0}, {1})",
              "spark": "endswith({0}, {1})", "snowflake": "ENDSWITH({0}, {1})"}),
    _str("like", 31, "str.match", 2, "bool", call=False),
    _str("substring", 32, "str.sub", 2, "str", "substr", call=False),
    _str("btrim", 33, "str.plain", 2, "str", "trim", call=False),
    _str("ltrim", 34, "str.plain", 2, "str", "trim", call=False),
    _str("rtrim", 35, "str.plain", 2, "str", "trim", call=False),
    # Engines that reverse grapheme clusters agree on ASCII text.
    _str("reverse", 200, "str.ascii", 1, "str", expr=True, ascii="reverse",
         sql={"": "REVERSE({0})"}, ibis=("Reverse",)),
    # The code point of the first character, 0 for ''.
    _str("ascii", 201, "str.ascii", 1, "int", expr=True, ascii="ascii", sql={"": "ASCII({0})"},
         lift=("Ascii",), ibis=("StringAscii",)),
    _str("replace", 202, "str.match", 1, "str", call=False),
    Fn("repeat", 203, "strings", "str.plain", ("str", "int"), "str", "repeat",
       ibis=("Repeat",)),
    _str("ilike", 204, "str.ascii", 2, "bool", call=False),
    # The edit distance in characters.
    _str("levenshtein", 205, "str.ascii", 2, "int", expr=True, ascii="levenshtein",
         sql={"": "LEVENSHTEIN({0}, {1})", "snowflake": "EDITDISTANCE({0}, {1})"},
         lift=("Levenshtein",), ibis=("Levenshtein",)),
    _str("regexp_extract", 206, "str.ascii", 1, "str", "regex_extract", call=False),
    _str("regexp_replace", 207, "str.ascii", 1, "str", "regex_replace", call=False),
    # Lowercase hex of the UTF-8 bytes (#50; spark-digests).
    _str("md5", 208, "str.opaque", 1, "str", expr=True, sql={"": "md5({0})"}, lift=("MD5",)),
    _str("sha256", 209, "str.opaque", 1, "str", expr=True,
         sql={"": "sha256({0})", "spark": "sha2({0}, 256)"}),
)  # fmt: skip

#: The reference's operations on doubles whose result tells `-0.0` from
#: `+0.0` beyond `canon` (ruling 160): `atan2` (either argument), IEEE
#: division (`BinFn.fdivIeee`, the divisor) and `power` (`BinFn.fpow`, the base
#: under a negative exponent). The reference casts no double to text. Every
#: other operation on doubles maps the two zeros into one class. An engine
#: whose read of a zero's sign can differ from the stored value (Snowflake,
#: recorded privately) admits these only refused or guarded;
#: `test_sql_snowflake.py::test_zero_sign_readers_are_refused_or_guarded`
#: checks it, one check per name.
ZERO_SIGN_READERS: tuple[str, ...] = ("atan2", "fdivIeee", "fpow")

#: The rows by name and by each alias.
BY_NAME: Mapping[str, Fn] = MappingProxyType(
    {n: f for f in FUNCTIONS for n in (f.name, *f.aliases)}
)


def area(name: str) -> tuple[Fn, ...]:
    """The rows of one area."""
    return tuple(f for f in FUNCTIONS if f.area == name)


def kinds(area_: str, un: bool) -> dict[str, FixedKind]:
    """The result kinds of an area's `Un` (or `Bin`) operations that are not
    booleans (`UN_KINDS`, `BIN_KINDS`)."""
    return {f.op: f.result for f in area(area_) if f.op and f.un == un and f.result != "bool"}


def sql(fn: Fn, dialect: str) -> str | No | None:
    """The row's SQL for `dialect`, its default, or `None`."""
    return fn.sql.get(dialect, fn.sql.get(""))


# -- aggregates -----------------------------------------------------------------


@dataclass(frozen=True)
class Agg:
    """An aggregate, by the name its measure has in a plan, with what the SQL
    lift makes of it (#3391)."""

    name: str
    """Substrait's name, or sverify's own for a function Substrait lacks."""
    lift: tuple[str, ...] = ()
    """SQLGlot's nodes that the lift reads as this aggregate."""
    ordered: bool = False
    """It takes its rows in the order of its ORDER BY (#810)."""
    holistic: bool = False
    """It needs every value of a group (#53)."""
    paired: bool = False
    """It aggregates a pair of values."""


AGGREGATES: tuple[Agg, ...] = (
    Agg("count", lift=("Count",)),
    Agg("sum", lift=("Sum",)),
    Agg("avg", lift=("Avg",)),
    # `bool_and`/`bool_or` are `min`/`max` of booleans, FALSE < TRUE, as the
    # Ibis producer writes `all()`/`any()` (#810).
    Agg("min", lift=("Min", "LogicalAnd")),
    Agg("max", lift=("Max", "LogicalOr")),
    # The variance family (#433), as the Ibis producer writes them (#54):
    # each engine's own algorithm, of doubles or of integers converted.
    Agg("variance", lift=("Variance", "VariancePop")),
    Agg("std_dev", lift=("Stddev", "StddevSamp", "StddevPop")),
    Agg("covar_samp", lift=("CovarSamp",), paired=True),
    Agg("covar_pop", lift=("CovarPop",), paired=True),
    Agg("corr", lift=("Corr",), paired=True),
    # Exact quantiles, the mode and arg_min/arg_max (#53). DuckDB's `quantile`
    # is `quantile_disc`.
    Agg("median", lift=("Median",), holistic=True),
    Agg("quantile_cont", lift=("PercentileCont",), holistic=True),
    Agg("quantile_disc", lift=("PercentileDisc", "Quantile"), holistic=True),
    Agg("mode", lift=("Mode",), holistic=True),
    Agg("arg_min", lift=("ArgMin",), holistic=True),
    Agg("arg_max", lift=("ArgMax",), holistic=True),
    # Aggregates that take their rows in an order (#810).
    Agg("string_agg", lift=("GroupConcat",), ordered=True),
    Agg("array_agg", lift=("ArrayAgg",), ordered=True),
    # `any_value`: a non-NULL value of the group, as the Ibis producer writes
    # `arbitrary()` (#1920, #319).
    Agg("first", lift=("First", "AnyValue"), ordered=True),
    Agg("last", lift=("Last",), ordered=True),
)
