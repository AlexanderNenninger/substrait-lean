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
| Polars 2.1.0 | first, ascending and descending | [polars-null-order](../../engines/polars/facts/polars-null-order.json) |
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
| Polars 2.1.0 | half to even | `1.0` | [polars-decimal-arith](../../engines/polars/facts/polars-decimal-arith.json) |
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
| Polars 2.1.0 | NaN | [polars-double-arith](../../engines/polars/facts/polars-double-arith.json) |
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
| Polars 2.1.0 | `inf` | [polars-double-arith](../../engines/polars/facts/polars-double-arith.json), [polars-nonfinite-aggregates](../../engines/polars/facts/polars-nonfinite-aggregates.json) |
| Spark 4.3.0 | `inf`, in ANSI mode and out of it | [spark-double-arith](../../engines/spark/facts/spark-double-arith.json), [spark-sum-double](../../engines/spark/facts/spark-sum-double.json) |

Sverify's reference raises when an operation on finite doubles gives `±inf`,
an inferred precondition that `verify` proves from the bounds or checks on
the data ([D38](../decisions.md#d38-no-operation-on-finite-doubles-overflows-to-infinity)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-3: statistics with too few values or infinite input

`corr` says what no input gives (null), and `variance` and `std_dev` say
nothing of when their nullable results are null. None says what `corr` of one
pair or of a constant side gives, what a sample variance of one value gives,
or what any of them gives over an infinity. No Substrait issue asks it; the
draft is a new issue proposing null where the statistic is undefined, as the
SQL standard has it, and `on_domain_error` for an infinite value. Record:
[ST-3](bugs/ST-3.json).

| Engine | `corr` of one pair or a constant side | `variance` of `[inf, 1]` | Fact |
|---|---|---|---|
| DuckDB 2.0.0 | NaN | NaN | [duckdb-corr](../../engines/duckdb/facts/duckdb-corr.json), [duckdb-nonfinite-aggregates](../../engines/duckdb/facts/duckdb-nonfinite-aggregates.json) |
| Polars 2.2.0 | NaN | NaN | [polars-corr](../../engines/polars/facts/polars-corr.json), [polars-nonfinite-aggregates](../../engines/polars/facts/polars-nonfinite-aggregates.json) |
| Spark 4.3.0 | NULL | NaN | [spark-corr](../../engines/spark/facts/spark-corr.json), [spark-nonfinite-aggregates](../../engines/spark/facts/spark-nonfinite-aggregates.json) |

The core's `stat_degenerate` option allows NULL, NaN or a raise. Sverify's
reference gives NULL where the statistic is undefined
([D30](../decisions.md#d30-statistical-aggregates-are-correctly-rounded-exact-moments))
and raises over an infinity, whose deviation would create a NaN
([D37](../decisions.md#d37-no-operation-creates-a-nan)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-4: NaN and `-0.0` in comparisons, groups and sorts

`fp32` and `fp64` have IEEE 754's range and precision, `equal` is `x == y`,
and only `index_in` has `nan_equality`. Nothing says whether NaN equals
NaN, groups with it or matches it in a join, where it sorts, or whether
`-0.0` and `0.0` are one group; a sort follows a "quality function" defined
for no type. The draft PR
[substrait#1322](https://github.com/substrait-io/substrait/pull/1322) leaves
NaN in `RANGE` frames implementation-defined. The draft is a new issue
proposing the engines' total order where relations compare or sort, and
`nan_equality` on the comparison functions. Record: [ST-4](bugs/ST-4.json).

| Engine | `NaN = NaN`; NaN in a sort | `-0.0` and `0.0` | Fact |
|---|---|---|---|
| DuckDB 2.0.0 | true, one group; above `+inf` | equal, one group | [duckdb-nan-equality](../../engines/duckdb/facts/duckdb-nan-equality.json), [duckdb-R14](../../engines/duckdb/facts/duckdb-R14.json) |
| Polars 2.2.0 | true, one group; above `+inf` | equal, one group | [polars-nan-equality](../../engines/polars/facts/polars-nan-equality.json), [polars-nan-order](../../engines/polars/facts/polars-nan-order.json), [polars-zero-order](../../engines/polars/facts/polars-zero-order.json) |
| Spark 4.3.0 | true, one group; above `+inf` | equal, one group | [spark-nan-equality](../../engines/spark/facts/spark-nan-equality.json), [spark-nan-order](../../engines/spark/facts/spark-nan-order.json), [spark-zero-order](../../engines/spark/facts/spark-zero-order.json) |

Sverify's reference has one NaN, equal to itself and above `+inf`, and one
zero, wherever rows are compared for identity
([D36](../decisions.md#d36-doubles-have-one-zero-and-one-nan)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-6: rounding in a cast to an integer

The cast expression describes its failure behaviour and nothing on how a
floating-point or decimal value becomes an integer, and
`FAILURE_BEHAVIOR_UNSPECIFIED` is not described. No Substrait issue asks the
rounding; the draft is a new issue proposing truncation toward zero, with
`round` before the cast for another rule, and a comment on
[substrait#1069](https://github.com/substrait-io/substrait/issues/1069),
which collects meaningful `*_UNSPECIFIED` values and does not list the cast.
Record: [ST-6](bugs/ST-6.json).

| Engine | `fp64` to integer | decimal to integer | Fact |
|---|---|---|---|
| DuckDB 2.0.0 | half to even | half away from zero | [duckdb-R9](../../engines/duckdb/facts/duckdb-R9.json) |
| Polars 2.2.0 | truncates | not probed | [polars-cast-double-to-int](../../engines/polars/facts/polars-cast-double-to-int.json) |
| Spark 4.3.0 | truncates | truncates | [spark-cast-double-to-int](../../engines/spark/facts/spark-cast-double-to-int.json) |

Sverify's reference truncates toward zero and reads an unspecified failure
behaviour as raising
([D42](../decisions.md#d42-the-references-value-of-the-options-no-earlier-decision-states)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-10: simple or full case mapping

`upper` and `lower` with `char_set: UTF8` point at UTR #10's
utf8_unicode_ci, a collation, and nothing says whether
Unicode's simple mapping (one code point to one) or its full mapping (which
can change the length) applies. The `varchar<L1>` signatures keep the
input's length, which the full mapping can exceed. The test cases set a
`full_unicode` option the YAML does not define, which ST-15's
[substrait#1354](https://github.com/substrait-io/substrait/issues/1354)
reports. The draft is a new issue proposing a `case_mapping` option,
`SIMPLE` or `FULL`. Record: [ST-10](bugs/ST-10.json).

| Engine | `upper('ß')`, `lower('ΣΑΣ')` | Fact |
|---|---|---|
| DuckDB 2.0.0 | `ẞ`, `σασ` (simple) | [duckdb-case-mapping](../../engines/duckdb/facts/duckdb-case-mapping.json) |
| Polars 2.2.0 | `SS`, `σας` (full) | [polars-case](../../engines/polars/facts/polars-case.json) |
| Spark 4.3.0 | `SS`, `σας` (full) | [spark-case](../../engines/spark/facts/spark-case.json) |

Sverify's reference maps a character as every engine maps it and raises on
one they map differently
([D51](../decisions.md#d51-case-mapping-has-the-value-the-engines-agree-on)).

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-12: operands of `and` and `or`, and the rows a condition sees

`IfThen`, `Switch` and `coalesce` are specified lazy, so a raise in a branch
not taken does not happen. `and` and `or` give Kleene truth tables only, and
nothing says whether a filter or join condition may run on rows a relation
below it removes. Both decide whether a plan with a failing function (a
division by zero, a cast) raises. No Substrait issue asks it; the draft is a
new issue proposing that only `IfThen`, `Switch` and `coalesce` promise not
to evaluate an operand, so a producer guards with `IfThen`. Record:
[ST-12](bugs/ST-12.json).

| Engine | `AND`, `OR` | A condition moved below a filter or join | Fact |
|---|---|---|---|
| DuckDB 2.0.0 | lazy in a filter, eager as a value | a raising filter crosses a join | [duckdb-exec-short-circuit](../../engines/duckdb/facts/duckdb-exec-short-circuit.json), [duckdb-exec-filter-pushdown](../../engines/duckdb/facts/duckdb-exec-filter-pushdown.json) |
| Polars 2.2.0 | every operand evaluated | a strict cast sees the rows left after pushdown | [polars-exec-when-eager](../../engines/polars/facts/polars-exec-when-eager.json), [polars-exec-predicate-pushdown](../../engines/polars/facts/polars-exec-predicate-pushdown.json) |
| Spark 4.3.0 | left to right, short-circuit | filters can move below projections | [spark-exec-evaluation-order](../../engines/spark/facts/spark-exec-evaluation-order.json) |

Sverify counts a raise that any of these orders reaches: its guards look for
raises on the plan without the filters an engine may reorder (`Rel.loose`).
The proposal states that reading.

Status: not posted; the maintainer is discussing it with the Substrait
community first.

## ST-16: a logarithm of zero that is `NULL`

The logarithms' `on_log_zero` takes `NAN`, `ERROR` and `MINUS_INFINITY`,
while their `on_domain_error` takes `NULL` too. Spark returns NULL for the
logarithm of zero, so Substrait cannot express Spark's `ln(0)`. The test
cases expect NULL under `on_log_zero: NAN`, which
[substrait#1354](https://github.com/substrait-io/substrait/issues/1354)
reports. The draft is a new issue proposing `NULL` as a fourth value.
Record: [ST-16](bugs/ST-16.json).

| Engine | `ln(0.0)` | Fact |
|---|---|---|
| DuckDB 2.0.0 | `-inf` | [duckdb-R15-math-domain](../../engines/duckdb/facts/duckdb-R15-math-domain.json) |
| Polars 2.2.0 | `-inf` | [polars-math-domain](../../engines/polars/facts/polars-math-domain.json) |
| Spark 4.3.0 | NULL, in ANSI mode and out of it | [spark-math-domain](../../engines/spark/facts/spark-math-domain.json) |

Sverify's reference raises on a logarithm of zero
([D37](../decisions.md#d37-no-operation-creates-a-nan)). Spark's profile
states its NULL at `x ≤ 0`, `-0.0` included, and a plan verified under the
reference raises before it reaches one.

Status: not posted; the maintainer is discussing it with the Substrait
community first.
