"""The shims of the translation from the reference to Polars (#444).

Internal: `polars_engine` uses them; not part of sverify's public API.

A plan verified under the reference runs on Polars natively wherever Polars
2.1.0 already gives a value the reference allows. Where Polars gives another
value on inputs the reference does not raise on, the translation writes a
shim: one small function here per value choice of the reference that Polars
lacks (`docs/core-semantics.md`, "Obligations, option by option", and its
Polars example). Each shim is a row of `SHIMS`, named as its Lean lemma
(`Polars.<name>`), with the option it discharges and the engine fact that
says what Polars does natively (`engines/polars/facts/`). The scalar functions
`Profile.polars` states are not here: the generated lowering writes them
(`sverify_polars.lowering`, the truncating `//` and `%`, and `round` and
`ceil` without `-0.0`), proved by `Lowering.polars_exact` (#271).

Polars's error-side differences (wrapping integers, `NULL` for a zero
divisor, NaN from `inf - inf`) need no shim: the reference raises there, so a
verified plan never reaches them. Where a precondition is checked on the data
(`Report.assumed`), a guard raises before Polars's value is used: the flags
of `GUARDS`, one per issue of `analysis/Sverify/Analysis/Safety.lean`, by its
`Issue.name`.
"""

from __future__ import annotations

from dataclasses import dataclass

import polars as pl

from sverify_polars import lowering

I64_MIN, I64_MAX = -(2**63), 2**63 - 1


@dataclass(frozen=True)
class Shim:
    """One value choice of the reference that Polars makes differently."""

    name: str
    """The Python function and the Lean lemma (`Polars.<name>`)."""
    option: str
    """The option it discharges (`core/Sverify/Core/Options.lean`)."""
    reference: str
    """The reference's choice."""
    polars: str
    """What Polars 2.1.0 does natively."""
    fact: str
    """The fact that records it (`engines/polars/facts/<fact>.json`)."""
    cost: str
    """`argument`: a written argument, free at run time; `expression`: extra
    per-row or per-group expressions."""


@dataclass(frozen=True)
class Guard:
    """A precondition checked on the data, where Polars answers and the
    reference raises."""

    issue: str
    """The issue's `Issue.name` (`analysis/Sverify/Analysis/Safety.lean`)."""
    flag: str
    """The function here that flags the rows or groups it hits."""
    polars: str
    """What Polars gives instead of raising."""
    fact: str


SHIMS: tuple[Shim, ...] = (
    Shim("null_order", "null_order", "as the key states; NULLS_LAST for UNSPECIFIED",
         "NULLS_FIRST in both directions", "polars-null-order", "argument"),
    Shim("tie_order", "tie_order", "ANY; Rel.eval keeps input order",
         "undocumented without maintain_order", "polars-sort-stability-streaming", "argument"),
    Shim("round_half_away", "rounding", "TIE_AWAY_FROM_ZERO (fp.round)",
         "TIE_TO_EVEN", "polars-round", "argument"),
    Shim("sum_empty_null", "empty_group_aggregates", "NULL for no values",
         "0 (sum0)", "polars-sum-int", "expression"),
    Shim("avg_int_declared", "avg_int_result", "DECLARED_TYPE: the exact mean, truncated",
         "Float64 mean", "polars-avg-int", "expression"),
    Shim("one_zero", "zero_sign", "ONE_ZERO, also as a group key: on read and after each "
         "operation that can give -0.0", "IEEE: -0.0 kept; a group's key is its first zero",
         "polars-zero-sign-streaming", "expression"),
    Shim("substring_wrap", "negative_start", "WRAP_FROM_END",
         "str.slice: a negative offset counts from the end, by characters",
         "polars-substring", "expression"),
    Shim("decimal_round_half_away", "decimal_rescale",
         "TIE_AWAY_FROM_ZERO: a cast to a smaller scale; a product at scale s1 + s2",
         "TIE_TO_EVEN, and a product at scale max(s1, s2)", "polars-decimal-casts",
         "expression"),
    Shim("decimal_div_half_away", "decimal_rescale",
         "TIE_AWAY_FROM_ZERO: AVG at scale s + 4, sverify_decimal_div",
         "mean is a Float64; / rounds half to even", "polars-decimal-arith", "expression"),
    Shim("max_nan_greatest", "nan_order", "GREATEST: MAX of a group with a NaN is NaN",
         "IGNORED: min and max skip NaN unless every value is NaN", "polars-min-max-nan",
         "expression"),
)  # fmt: skip

GUARDS: tuple[Guard, ...] = (
    Guard("overflow", "int_overflows", "wraps (two's complement)", "polars-int-arith"),
    Guard("overflow", "div_overflows", "MIN // -1 wraps to MIN", "polars-int-divide"),
    Guard("division by zero", "zero_divisor", "NULL", "polars-int-divide"),
    Guard("SUM overflow", "sum_leaves_i64", "wraps", "polars-sum-int"),
    Guard("domain error", "sum_makes_nan", "NaN from +inf and -inf",
          "polars-nonfinite-aggregates"),
    Guard("overflow to infinity", "makes_infinite", "±inf (IEEE)", "polars-double-arith"),
    Guard("domain error", "fractional_power_of_negative",
          "x ** 0.5 is sqrt(x): NaN for -inf, where IEEE pow gives +inf", "polars-double-arith"),
)  # fmt: skip


# --- Sorts ---------------------------------------------------------------------

#: `(descending, nulls_last)` per Substrait direction. Polars puts NULLs first
#: in both directions by default (polars-null-order), so every key states its
#: placement. An `UNSPECIFIED` direction (or none: protobuf's JSON leaves the
#: default out) is the model's default `SortKey`: ascending, NULLs last (D8).
SORT_DIRECTIONS: dict[str | None, tuple[bool, bool]] = {
    "SORT_DIRECTION_ASC_NULLS_FIRST": (False, False),
    "SORT_DIRECTION_ASC_NULLS_LAST": (False, True),
    "SORT_DIRECTION_DESC_NULLS_FIRST": (True, False),
    "SORT_DIRECTION_DESC_NULLS_LAST": (True, True),
    "SORT_DIRECTION_UNSPECIFIED": (False, True),
    None: (False, True),
}


def null_order(direction: str | None) -> tuple[bool, bool] | None:
    """`(descending, nulls_last)` for a sort key's direction; None for one the
    reference has no order for (`CLUSTERED`)."""
    return SORT_DIRECTIONS.get(direction)


#: Ties keep their input order, as `Rel.eval`'s stable `mergeSort` does. The
#: reference leaves the order of ties open (`tie_order = ANY`), so this is
#: only needed where the plan's result depends on it (a `FETCH` after the
#: sort, D10); it is written on every sort, so reruns agree.
TIE_ORDER = {"maintain_order": True}


def tie_order() -> dict[str, bool]:
    return dict(TIE_ORDER)


# --- Doubles -------------------------------------------------------------------


def one_zero(e: pl.Expr) -> pl.Expr:
    """`-0.0` as `0.0` (`zero_sign = ONE_ZERO`). Not `e + 0.0`: eager Polars
    skips adding a zero."""
    return pl.when(e == 0.0).then(pl.lit(0.0, pl.Float64)).otherwise(e)


def is_negative_zero(e: pl.Expr) -> pl.Expr:
    """Is `e` `-0.0` (NULL for NULL)? `1 / e` is `-inf` only there."""
    return (e == 0.0) & ((pl.lit(1.0, pl.Float64) / e) < 0.0)


def ieee_zero_sum(r: pl.Expr, x: pl.Expr, y: pl.Expr, subtract: bool) -> pl.Expr:
    """`r`, the sum or difference `x ± y`, with IEEE's sign where it is zero:
    `-0.0` only for `-0.0 + -0.0` and `-0.0 - 0.0`, else `0.0`. Polars's literal
    kernels return `-0.0 + 0.0` as `-0.0` and `0.0 - 0.0` as `-0.0`, and a
    one-row morsel of the streaming engine gives `0.0` for two columns
    (polars-zero-sign-streaming)."""
    neg = is_negative_zero(x) & (
        (y == 0.0) & ~is_negative_zero(y) if subtract else is_negative_zero(y)
    )
    return (
        pl.when(r == 0.0)
        .then(pl.when(neg).then(pl.lit(-0.0, pl.Float64)).otherwise(0.0))
        .otherwise(r)
    )


def ieee_zero_power(r: pl.Expr, x: pl.Expr, y: pl.Expr) -> pl.Expr:
    """`r`, `x ** y`, with libm's zero sign: `-0.0` only for a negative base (or
    `-0.0`) to an odd integer power. Polars computes `x ** 0.5` as `sqrt(x)`, so
    `(-0.0) ** 0.5` is `-0.0` there, where `pow` gives `+0.0`."""
    odd = (y.abs() % 2.0) == 1.0
    keeps = ((x < 0.0) | is_negative_zero(x)) & odd
    return pl.when(is_negative_zero(r) & ~keeps).then(pl.lit(0.0, pl.Float64)).otherwise(r)


def round_half_away(e: pl.Expr) -> pl.Expr:
    """`ROUND` to an integer, halves away from zero (`roundMag`); Polars's
    default rounds them to even (polars-round)."""
    return e.round(0, mode="half_away_from_zero")


def makes_infinite(y: pl.Expr, *xs: pl.Expr) -> pl.Expr:
    """Do the finite doubles `xs` give the `±∞` `y` (`BinFn.infIssue`, #575)?
    NULL for NULL."""
    finite = xs[0].is_finite()
    for x in xs[1:]:
        finite = finite & x.is_finite()
    return finite & y.is_infinite()


def fractional_power_of_negative(x: pl.Expr, y: pl.Expr) -> pl.Expr:
    """A negative base, `-inf` included, to a finite power that is not a
    whole number: the reference's domain error for `power`. Polars computes
    `x ** 0.5` as `sqrt(x)`, NaN for `-inf` (IEEE's `pow` gives `+inf`), so
    the guard covers that input too (`Polars.fractional_power_of_negative`,
    `engines/polars/Sverify/Polars/Shims.lean`)."""
    return (x < 0.0) & y.is_finite() & (y.floor() != y)


# --- Integers ------------------------------------------------------------------


def int_overflows(a: pl.Expr, b: pl.Expr, op: str) -> pl.Expr:
    """Does `a op b` leave 64 bits (`Issue.wraps`)? Polars wraps instead
    (polars-int-arith); the check runs on 128 bits."""
    x, y = a.cast(pl.Int128), b.cast(pl.Int128)
    w = {"add": x + y, "subtract": x - y, "multiply": x * y}[op]
    return (w < I64_MIN) | (w > I64_MAX)


def div_overflows(a: pl.Expr, b: pl.Expr) -> pl.Expr:
    """`MIN / -1`, which Polars wraps to `MIN` (`Issue.overflow`)."""
    return (a == I64_MIN) & (b == -1)


def zero_divisor(a: pl.Expr, b: pl.Expr) -> pl.Expr:
    """A zero divisor of a value that is not NULL (`Issue.divByZero`); Polars
    gives NULL."""
    return a.is_not_null() & b.eq(0)


# --- Decimals ------------------------------------------------------------------
#
# On unscaled values, `Int128`s of at most 38 digits; Polars's `Int128`
# arithmetic wraps silently, so each step stays within 128 bits.


def _i128(n: int) -> pl.Expr:
    return pl.lit(n, pl.Int128)


def decimal_round_half_away(u: pl.Expr, k: int) -> pl.Expr:
    """The unscaled decimal `u` brought to a scale `k ≥ 1` digits smaller,
    halves away from zero (`decimal_rescale = TIE_AWAY_FROM_ZERO`,
    `roundDiv10`); Polars's cast rounds them to even (polars-decimal-arith).
    `|u| + 5·10ᵏ⁻¹ < 1.5·10³⁸` fits 128 bits."""
    q = (u.abs() + _i128(5 * 10 ** (k - 1))) // _i128(10**k)
    return pl.when(u < 0).then(_i128(0) - q).otherwise(q)


def decimal_div_half_away(x: pl.Expr, n: pl.Expr, k: int) -> tuple[pl.Expr, pl.Expr]:
    """`x · 10ᵏ / n` rounded half away from zero (`roundDivInt?`), for the
    unscaled decimal `x`, an integer `n ≠ 0` (64 bits) and `k ≤ 18`; Polars's
    division rounds to even (polars-decimal-arith). With `|x| = a·|n| + b`,
    the quotient is `a·10ᵏ + ⌊(2b·10ᵏ + |n|) / 2|n|⌋`, and `2b·10ᵏ < 2⁶⁴·10¹⁸`
    fits 128 bits. The second value flags an `a ≥ 10³⁸⁻ᵏ`, whose quotient has
    more than 38 digits (and would leave 128 bits)."""
    an = n.abs()
    an = pl.when(an == 0).then(_i128(1)).otherwise(an)
    ax = x.abs()
    a, b = ax // an, ax % an
    bad = a >= _i128(10 ** (38 - k))
    q = pl.when(bad).then(_i128(0)).otherwise(a) * _i128(10**k) + (_i128(2 * 10**k) * b + an) // (
        _i128(2) * an
    )
    return pl.when((x < 0) != (n < 0)).then(_i128(0) - q).otherwise(q), bad


# --- Strings -------------------------------------------------------------------


def substring_wrap(start: pl.Expr, s: pl.Expr) -> pl.Expr:
    """`Text.substrWrap`'s start: a negative one counts from the end of `s`, in
    characters (`negative_start = WRAP_FROM_END`), as a 1-based position for
    `Text.substr`. Polars's own negative offsets are 0-based from the end and
    clip differently (polars-substring), so the start is rewritten."""
    length = s.str.len_chars().cast(pl.Int64)
    return pl.when(start < 0).then(start + length + 1).otherwise(start)


# --- Aggregates ----------------------------------------------------------------


def sum_empty_null(total: pl.Expr, values: pl.Expr) -> pl.Expr:
    """`SUM` of no values is NULL; Polars's `sum` is 0 (polars-sum-int,
    polars-sum-float-streaming). `values` is the aggregated column, NULLs not counted."""
    return pl.when(values.count() == 0).then(None).otherwise(total)


def int_sum(values: pl.Expr) -> pl.Expr:
    """The exact `SUM` of integers, on 128 bits, NULL for no values. Its
    result fits 64 bits unless `sum_leaves_i64`. (A cast of 128-bit values
    is none: Polars drops it.)"""
    return sum_empty_null(values.cast(pl.Int128).sum(), values)


def sum_leaves_i64(total: pl.Expr) -> pl.Expr:
    """Does a 128-bit `int_sum` leave 64 bits (`Issue.sumWraps`)? Polars
    wraps (polars-sum-int)."""
    return (total < I64_MIN) | (total > I64_MAX)


def avg_int_declared(values: pl.Expr) -> pl.Expr:
    """`AVG` of integers in the declared integer type (`AggFn.iavg`): the
    exact mean truncated toward zero; Polars's `mean` is a `Float64`
    (polars-avg-int). The sum is exact on 128 bits, and the mean of 64-bit
    values fits 64 bits. NULL for no values."""
    total = values.cast(pl.Int128).sum()
    n = values.count().cast(pl.Int128)
    # The generated table's truncating `//` (`sverify_polars.lowering`).
    q = lowering.render("idiv", [total, pl.when(n == 0).then(1).otherwise(n)])
    assert q is not None
    return pl.when(n == 0).then(None).otherwise(q).cast(pl.Int64)


def float_sum(values: pl.Expr) -> pl.Expr:
    """`SUM` of doubles: Polars's own order (sequential per group, pairwise
    per morsel, polars-sum-float-streaming), within the plan's bound of the
    reference's correctly rounded sum (D25); NULL for no values and one zero."""
    return one_zero(sum_empty_null(values.sum(), values))


def float_avg(values: pl.Expr) -> pl.Expr:
    """`AVG` of doubles: Polars's `mean` (polars-mean-float-streaming), NULL for no
    values natively; one zero."""
    return one_zero(values.mean())


def sum_makes_nan(values: pl.Expr) -> pl.Expr:
    """Do the values hold both `+∞` and `-∞`, whose sum Polars makes NaN
    (`nan_creation`, polars-nonfinite-aggregates)? The reference raises."""
    return (values == float("inf")).any() & (values == float("-inf")).any()


def agg_makes_infinite(result: pl.Expr, values: pl.Expr) -> pl.Expr:
    """Do finite values give a `±∞` `SUM` or `AVG` (`Measure.makesInf`,
    #575)?"""
    return values.is_finite().all() & result.is_infinite()


def min_ignore_nan(minimum: pl.Expr) -> pl.Expr:
    """`MIN` of doubles from Polars's `min`, which skips NaN unless every
    value is NaN (polars-min-max-nan): that agrees with NaN as the greatest
    double (`nan_order = GREATEST`). `f64::min` may keep either zero
    (polars-min-max-zero), so the result is read with one zero
    (`Polars.min_ignore_nan`)."""
    return one_zero(minimum)


def nan_through(var: pl.Expr, has_nan: pl.Expr) -> pl.Expr:
    """A variance or deviation from Polars's `var`/`std` and whether the
    group holds a NaN: NaN if it does, as `varOf` gives, wherever `var` is not
    NULL (no values, or a sample of one). Polars's streaming `group_by` over a
    one-row frame gives 0.0 for a NaN (polars-var-pop-one-nan); the guard is
    `Stat.nanGuard`, sound by `Stat.nanGuard_varStat`, as DuckDB's SQL
    (`Dialect.nan_through`). For `COVAR_*`, whose NULL cases Polars's `cov`
    gives as the reference does (polars-corr-degenerate-ungrouped), it is
    `Polars.covGuard`, sound by `Polars.covGuard_covStat`."""
    return pl.when(has_nan & var.is_not_null()).then(pl.lit(float("nan"))).otherwise(var)


def max_nan_greatest(maximum: pl.Expr, has_nan: pl.Expr) -> pl.Expr:
    """`MAX` of doubles from Polars's `max` and whether the group holds a NaN:
    NaN if it does, as NaN is the greatest double (`nan_order = GREATEST`),
    where Polars's `max` skips it (polars-min-max-nan); otherwise the `max`,
    read with one zero (polars-min-max-zero, `Polars.max_nan_greatest`). NULL
    without values, as Polars gives."""
    return pl.when(has_nan).then(pl.lit(float("nan"))).otherwise(one_zero(maximum))


def flat_side(all_nan: pl.Expr, any_nan: pl.Expr, minimum: pl.Expr, maximum: pl.Expr) -> pl.Expr:
    """Are a side's values all the same double (`Polars.flatSide`): every value
    NaN, or none NaN and Polars's `min` equal to its `max` (`==` of two
    doubles: one zero). Polars's `min` and `max` skip NaN (polars-min-max-nan),
    so `min = max` alone would call `[NaN, 1, 1]` flat."""
    return all_nan | (~any_nan & (minimum == maximum))


def corr_degenerate_null(
    corr: pl.Expr, pairs: pl.Expr, flat_x: pl.Expr, flat_y: pl.Expr, has_nan: pl.Expr
) -> pl.Expr:
    """`CORR` from Polars's `corr`, the number of pairs and whether a side is
    flat (`flat_side`): NULL for fewer than two pairs or a flat side, as the
    reference gives (D30), where Polars's own value is NaN grouped and NaN, 0
    or a number ungrouped, by thread count and morsel size
    (polars-corr-degenerate-ungrouped, ruling 291); NaN where a value is NaN;
    else Polars's `corr`, at most 1 in magnitude with NaN kept (D30's clamp,
    `Stat.clamp_near`). The guard is `Polars.corrGuard`, sound by
    `Polars.corr_degenerate_null`."""
    clamped = pl.when(corr.is_nan()).then(corr).otherwise(corr.clip(-1.0, 1.0))
    return (
        pl.when((pairs < 2) | flat_x | flat_y)
        .then(pl.lit(None, pl.Float64))
        .when(has_nan)
        .then(pl.lit(float("nan")))
        .otherwise(clamped)
    )
