# Substrait spec-gap proposals

The places where Substrait's specification leaves a plan's result open, each
recorded as a spec gap in [`bugs/`](bugs/) and drafted as a proposal for the
Substrait project (#1093). The sections follow #1093's order. None is posted: the maintainer is discussing them
with the Substrait community first. Each section gives the gap, what the
engines do today, and what Sverify does about it.

The engine tables cover DuckDB, Polars and Spark, each cell linking the
engine fact behind it. Snowflake's facts are kept privately and are left out.
The drafts themselves live outside this repository, beside the other upstream
reports ([`upstream-report` skill](../../.claude/skills/upstream-report/SKILL.md#spec-gap-proposals-1093)).

## ST-7: the unspecified sort direction

A sort field's direction is required, and `relations/basics.md` describes six
directions. The enum has a seventh, `SORT_DIRECTION_UNSPECIFIED`, the value a
field gets when a producer never sets one, and nothing says whether a consumer
rejects it or picks a direction and a NULL placement. It relates to
[substrait#213](https://github.com/substrait-io/substrait/issues/213), which
asks exactly this; the draft is a comment there proposing that the value is
invalid. Record: [ST-7](bugs/ST-7.json).

| Engine | NULL placement with no `NULLS FIRST` or `NULLS LAST` | Fact |
|---|---|---|
| DuckDB 2.0.0 | last, ascending and descending | [duckdb-F2](../../engines/duckdb/facts/duckdb-F2.json) |
| Polars 2.2.0 | first, ascending and descending | [polars-null-order](../../engines/polars/facts/polars-null-order.json) |
| Spark 4.3.0 | first ascending, last descending | [spark-null-order](../../engines/spark/facts/spark-null-order.json) |

Sverify reads the direction as ascending with the NULL placement open, and its
reference puts NULLs last ([D6](../decisions.md#d6-sort-keys-without-a-null-order),
[D8](../decisions.md#d8-the-references-null-order)). A window's or a
measure's key must state its direction.

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-8: decimal rounding

`functions_arithmetic_decimal.yaml` gives each function's result type and
nothing about how digits beyond the result's scale are dropped: always for
`divide`, and for `add`, `subtract` and `multiply` once the precision passes 38.
A cast to a smaller scale leaves it open too. It relates to
[substrait#1224](https://github.com/substrait-io/substrait/issues/1224), which
asks this for the precision-38 case; the draft is a comment there proposing a
`rounding` option. Record: [ST-8](bugs/ST-8.json).

| Engine | Tie rule when digits are dropped | `CAST(1.05 AS DECIMAL(2,1))` | Fact |
|---|---|---|---|
| DuckDB 2.0.0 | half away from zero | `1.1` | [duckdb-decimal-arith](../../engines/duckdb/facts/duckdb-decimal-arith.json) |
| Polars 2.2.0 | half to even | `1.0` | [polars-decimal-arith](../../engines/polars/facts/polars-decimal-arith.json) |
| Spark 4.3.0 | half away from zero | `1.1` | [spark-decimal-arith](../../engines/spark/facts/spark-decimal-arith.json) |

Sverify has one option for every place a decimal loses digits,
`decimal_rescale` ([core semantics](../core-semantics.md)), and its
reference rounds half away from zero
([D42](../decisions.md#d42-the-references-value-of-the-options-no-earlier-decision-states)).
Decimal division is refused until #27.

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-5: infinities with no IEEE number

`divide` says what happens at `inf / inf`: its `on_domain_error` option
decides. The floating-point `add`, `subtract` and `multiply` take only
`rounding`, and nothing says what `inf - inf`, `inf + (-inf)` or `0 * inf`
give. No Substrait issue asks it; the draft is a new issue proposing
`divide`'s `on_domain_error` for the three operations. Record:
[ST-5](bugs/ST-5.json).

| Engine | `inf - inf`, `inf + (-inf)`, `0 * inf` | Fact |
|---|---|---|
| DuckDB 2.0.0 | NaN | [duckdb-R15-double-arith](../../engines/duckdb/facts/duckdb-R15-double-arith.json) |
| Polars 2.2.0 | NaN | [polars-double-arith](../../engines/polars/facts/polars-double-arith.json) |
| Spark 4.3.0 | NaN, in ANSI mode and out of it | [spark-double-arith](../../engines/spark/facts/spark-double-arith.json) |

Sverify's reference creates no NaN: such an operation is an issue that
`verify` rules out or checks on the data
([D37](../decisions.md#d37-no-operation-creates-a-nan)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-9: floating-point overflow

Substrait's test cases expect `±inf` when finite floating-point inputs give a
result too large for the type, and no floating-point function offers an
option to raise. `sum` of `fp32` and `fp64` takes `overflow` values the
specification defines for integers only. No Substrait issue asks it; the
draft is a new issue proposing `overflow` on floating-point arithmetic, with
each value's meaning for floats. Record: [ST-9](bugs/ST-9.json).

| Engine | `1e308 * 10`, and `sum` of `1e308` and `1e308` | Fact |
|---|---|---|
| DuckDB 2.0.0 | `inf`; no double operation raises | [duckdb-double-overflow](../../engines/duckdb/facts/duckdb-double-overflow.json) |
| Polars 2.2.0 | `inf` | [polars-double-arith](../../engines/polars/facts/polars-double-arith.json), [polars-nonfinite-aggregates](../../engines/polars/facts/polars-nonfinite-aggregates.json) |
| Spark 4.3.0 | `inf`, in ANSI mode and out of it | [spark-double-arith](../../engines/spark/facts/spark-double-arith.json), [spark-sum-double](../../engines/spark/facts/spark-sum-double.json) |

Sverify's reference raises when an operation on finite doubles gives `±inf`,
an inferred precondition that `verify` proves from the bounds or checks on
the data ([D38](../decisions.md#d38-no-operation-on-finite-doubles-overflows-to-infinity)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-1: shift counts and bits shifted out

`shift_left`, `shift_right` and `shift_right_unsigned` in
`functions_arithmetic.yaml` have descriptions and no options. Nothing says
what a count below 0 or at least the base's width gives, or whether
`shift_left` may shift bits out of the top; the test cases allow a negative
base (`shift_left(-3::i64, 1::i32) = -6::i64`). No Substrait issue asks it;
the draft is a new issue, linking
[substrait#799](https://github.com/substrait-io/substrait/pull/799), which
added the functions, and proposing `on_domain_error` for the count and a
sentence that bits shifted out are dropped. Record: [ST-1](bugs/ST-1.json).

| Engine | Count outside `[0, width)` | Bits shifted out of `shift_left` | Fact |
|---|---|---|---|
| DuckDB 2.0.0 | `<<` raises; `>>` gives 0 | raises | [duckdb-R15-shift-left](../../engines/duckdb/facts/duckdb-R15-shift-left.json), [duckdb-R15-shift-right](../../engines/duckdb/facts/duckdb-R15-shift-right.json) |
| Polars 2.2.0 | no shift expression | no shift expression | [polars-int-shift](../../engines/polars/facts/polars-int-shift.json) |
| Spark 4.3.0 | count taken modulo the width | dropped | [spark-int-shift](../../engines/spark/facts/spark-int-shift.json) |

The core's `shift_range` option allows each recorded behaviour
([D3](../decisions.md#d3-behaviours-outside-the-yaml)). Sverify's reference
drops the bits shifted out and raises for a count outside `[0, 63]`, an
inferred precondition ([D2](../decisions.md#d2-raises-in-the-core)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-11: integer `power` with a negative exponent

`power(i64, i64)` returns `i64` and takes only `overflow`. A negative
exponent gives a fraction, and nothing says whether that is `0`, `NULL` or an
error. It relates to
[substrait#1001](https://github.com/substrait-io/substrait/pull/1001), a
closed pull request that proposed `fp64` results. The draft is a new issue
proposing integer `divide`'s `on_domain_error` for the integer `power`, with
a negative exponent as the domain error.
Record: [ST-11](bugs/ST-11.json).

| Engine | `power` of integers, `2 ** -1` | Fact |
|---|---|---|
| DuckDB 2.0.0 | no integer power: `0.5`, a double | [duckdb-int-pow](../../engines/duckdb/facts/duckdb-int-pow.json) |
| Polars 2.2.0 | raises `InvalidOperationError` | [polars-int-pow-exponent](../../engines/polars/facts/polars-int-pow-exponent.json) |
| Spark 4.3.0 | no integer power: `0.5`, a double | [spark-int-pow](../../engines/spark/facts/spark-int-pow.json) |

Sverify's reference raises on a negative exponent, an inferred precondition
([D2](../decisions.md#d2-raises-in-the-core)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-17: `replace` with an empty substring

`replace` in `functions_string.yaml` replaces "all occurrences of the
substring" and says nothing of an empty one, which occurs nowhere or at
every character boundary. The `varchar<L1>` signature returns the input's
length, which the second reading can exceed. No Substrait issue asks it; the
draft is a new issue proposing one sentence: an empty substring matches
nowhere. Record: [ST-17](bugs/ST-17.json).

| Engine | `replace('ab', '', 'x')` | Fact |
|---|---|---|
| DuckDB 2.0.0 | `'ab'` | [duckdb-replace-empty-pattern](../../engines/duckdb/facts/duckdb-replace-empty-pattern.json) |
| Polars 2.2.0 | `'xaxbx'` | [polars-string-natives](../../engines/polars/facts/polars-string-natives.json) |
| Spark 4.3.0 | not probed | none |

Sverify's reference returns the string unchanged, and the writers fold the
empty pattern
([D44](../decisions.md#d44-replace-with-an-empty-pattern-is-the-string-unchanged)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-18: decimal operands rescaled before they add

Decimal `add` and `subtract` give a result type that borrows scale past
precision 38, and nothing says whether each operand is brought to that scale
first or the exact sum is rescaled once. Under the YAML's own types the two
differ by a double rounding: `0.0000000004 + 0.0000000004` at `dec<38,10>`
is `0.000000000` one way and `0.000000001` the other, at `dec<38,9>`. It
relates to [substrait#1224](https://github.com/substrait-io/substrait/issues/1224),
ST-8's thread; the draft is a comment there proposing the exact sum,
rescaled once. Record: [ST-18](bugs/ST-18.json).

| Engine | Order | Fact |
|---|---|---|
| DuckDB 2.0.0 | each operand cast to the result type, raising where the exact sum fits | [duckdb-decimal-addsub-operand-cast](../../engines/duckdb/facts/duckdb-decimal-addsub-operand-cast.json) |
| Polars 2.2.0 | not probed | none |
| Spark 4.3.0 | the exact sum, rescaled half away from zero | [spark-decimal-arith](../../engines/spark/facts/spark-decimal-arith.json) |

Sverify's reference brings each operand to the result's scale, as DuckDB
does, and raises where one does not fit, an inferred precondition
([D56](../decisions.md#d56-decimal--and---check-each-operand-at-the-results-scale)).
Its result type keeps the larger scale, so each operand's rescale is exact
and can only overflow: the double rounding above does not arise under the
reference, and the reference takes neither side of the YAML's question.
The proposal takes Spark's order, which leaves one rounding for ST-8's
option to govern.

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-2: the domain of `atan2`

`atan2` takes `on_domain_error: [NAN, ERROR]`, and nothing says what its
domain is. The test cases give `atan2(0.0::fp32, 0.0::fp32) = 0.0::fp32` with
no option set, so whether `on_domain_error: ERROR` raises there is open. The
description, "x/y pairs", does not say which argument is the numerator; the
test cases make it the first. No Substrait issue asks it; the draft is a new
issue proposing that results follow IEEE 754, signed zeros included, with the
argument order stated. Record: [ST-2](bugs/ST-2.json).

| Engine | `atan2(0.0, 0.0)` | Fact |
|---|---|---|
| DuckDB 2.0.0 | `0` | [duckdb-R15-atan2](../../engines/duckdb/facts/duckdb-R15-atan2.json) |
| Polars 2.2.0 | `0` | [polars-atan2](../../engines/polars/facts/polars-atan2.json) |
| Spark 4.3.0 | `0` | [spark-math-domain](../../engines/spark/facts/spark-math-domain.json) |

Sverify's reference raises where the result depends on a zero's sign, a zero
first argument with a second at most 0, under `on_domain_error`
([D76](../decisions.md#d76-the-reference-raises-where-a-zeros-member-decides-the-result)).
The proposal takes the engines' reading.

Status: not posted; the maintainer is discussing it with the Substrait
community first.
