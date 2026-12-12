# Spark characterization

What open-source Spark does at each of the core's options
([core-semantics.md](../../../docs/core-semantics.md)), recorded as facts, one
JSON document each in [facts/](./), in the format of
[fact.schema.json](../../fact.schema.json) (`python -m sverify_dev.facts` checks
them). They are the evidence `Profile.spark`
(`engines/spark/Sverify/Spark/Profile.lean`, the profile `verify(semantics="spark")`
checks under; [Spark as a
profile](../../../docs/engine-profiles.md#spark-as-a-profile), #739) and its row
of the realizability table are built from. Databricks and Photon are out of scope.

Spark here is 4.3.0: the Python package `pyspark` 4.3.0, the version
`uv.lock` pins, and its sources at tag
[`v4.3.0`](https://github.com/apache/spark/tree/v4.3.0) (commit `98bc0212`).
The facts' `engine_version` is `4.3.0`. What is probed is Spark SQL, which
`sverify_spark.engine` writes plans to (`sverify_spark.dialect`), on a local
session.

Each fact names the items of the characterization checklist
([areas.json](../../areas.json)) it settles; `python -m sverify_dev.facts
--coverage spark` lists them, and the rows of the engine choice tables each
fact settles. Every row and item is settled.

## How the facts are judged

The facts are judged as every engine's are
([../README.md](../../README.md#how-the-facts-are-judged)). A fact's `status` is `open` where Spark differs from the reference and
the profile has not decided how to bridge it, and `no-finding` where Spark
gives the reference natively under the settings it records.

Spark's behaviour turns on one setting above all: `spark.sql.ansi.enabled`,
on by default since 4.0 and in sverify's session (`SPARK_CONF` in
`sverify_spark.dialect`). With it on, integer overflow, division by zero, bad
casts and indexes out of range raise, as the reference's defaults do. With
it off they wrap or give NULL. Every probe runs under both, and each fact
says what each gives; its `status` judges the ANSI behaviour, the one the
profile targets. The other settings that change results are in
[exec-settings](spark-exec-settings.json).

## The probes

`python -m sverify_dev.probe_spark` (`python/tools/sverify_dev/probe_spark.py`)
writes [probes.json](../probes/probes.json): 273 SQL queries, each with its result.
Every query runs four times on one local session, with ANSI on and off, and
on each of Spark's two paths for a small query:

- folded: the optimizer evaluates a query over a `VALUES` table on the
  driver with the interpreted expressions (`ConvertToLocalRelation`,
  `ConstantFolding`), as it does for the small tables sverify hands Spark;
- codegen: those two rules are excluded, so the query runs as a job with
  whole-stage code generation, as it does over a real table.

Where the two paths agree, an entry keeps one result per ANSI setting
(`ansi=true`, `ansi=false`); where they differ, both
(`ansi=true folded`, `ansi=true codegen`). Facts cite the entries by their
`construct`. A JVM is too heavy for the test suite, so no test checks the
file is current; rerun it after a Spark upgrade, on homelab under
CLAUDE.md's rules:

```bash
cd python && uv run python -m sverify_dev.probe_spark --write
```

The probes ran on homelab: Linux x86-64, OpenJDK 21.0.12, `local[2]`,
session time zone UTC, `spark.sql.timestampType=TIMESTAMP_NTZ`. The order of
ties after a shuffle varies between runs (`sort-ties`), so a rerun can change
those entries. The trigonometric functions use `java.lang.Math` and a NaN
that arithmetic creates takes the CPU's sign, so their last bit and that sign
are the platform's ([exec-platform](spark-exec-platform.json)).

Most facts also cite Spark's docs or its source at `v4.3.0`. Seven findings are upstream bugs, SP-1 to SP-7 in
[upstream/bugs](../../../docs/upstream/bugs/), and one a spec gap,
[ST-16](../../../docs/upstream/bugs/ST-16.json).

## Spark's tests

Spark ships its SQL tests with their expected output at each release tag:
the queries in `sql/core/src/test/resources/sql-tests/inputs/` and the golden
files `results/*.sql.out` that `SQLQueryTestSuite` checks. Those under
`results/` run with ANSI on, those under `results/nonansi/` with it off, in
the time zone America/Los_Angeles. A fact's `engine-test` check links each
case that pins its behaviour at `v4.3.0`, from its `-- !query` line to its
last line of output, with a note on what it shows.

`python -m sverify_dev.spark_tests` (`python/tools/sverify_dev/spark_tests.py`)
clones the tests at the tag into `~/.cache/sverify/spark-tests` (a sparse
clone, about 20 MB) and searches them; `check` checks that every link names a
case of a golden file at the tag, and `replay` runs a golden file on the
local `pyspark` and compares the output (it needs a JVM):

```bash
cd python
uv run python -m sverify_dev.spark_tests search 'try_add\(' --file nonansi
uv run python -m sverify_dev.spark_tests check
```

`python -m sverify_dev.spark_replay` (`python/tools/sverify_dev/spark_replay.py`, #2615)
replays the golden files against `Rel.eval`, as `sverify_dev.slt` does for DuckDB's
sqllogictests. It reads each file's setup into tables, lifts each query with the Spark
SQL front end (#866), and compares the model's rows with the golden output, parsed by
type. A query enters the gate only where sverify's own Spark session, under
`SPARK_CONF`, reproduces the golden output (the control, `--control` on homelab,
[control.json](../replay/control.json)). The ledgers are in [../replay/](../replay/),
one per golden file:

<!-- replay:start -->
Totals over 16290 queries of Spark's `v4.3.0` golden files: 823 agree, 0 disagree, 9064 refused, 6403 skipped; skipped by reason: settings 4304, setup 1879, nondeterministic 118, ties 51, error 38, unparsed 13; refused by what each waits on: #866 7661, design 954, #1725 265, #27 103, #320 33, SG-12 31, SG-15 17. 1 of the agreements rests on a cell whose text is ambiguous (a string `NULL`). Spark, running the lowered plan, gives the golden rows for 780 of the 822 agreements on rows ([engine.json](../replay/engine.json)); refused 42.

| File | Agree | Disagree | Refused | Skipped | Refused by |
|---|---:|---:|---:|---:|---|
| [alias-resolution-edge-cases](../replay/alias-resolution-edge-cases.json) | 1 | 0 | 5 | 0 | #866 4, design 1 |
| [cast](../replay/cast.json) | 13 | 0 | 157 | 100 | #866 148, design 6, #1725 3 |
| [column-resolution-aggregate](../replay/column-resolution-aggregate.json) | 1 | 0 | 4 | 4 | design 2, #866 2 |
| [column-resolution-sort](../replay/column-resolution-sort.json) | 1 | 0 | 2 | 0 | #866 2 |
| [columnresolution-views](../replay/columnresolution-views.json) | 6 | 0 | 0 | 7 |  |
| [comments](../replay/comments.json) | 9 | 0 | 0 | 0 |  |
| [cte](../replay/cte.json) | 4 | 0 | 24 | 19 | #866 17, design 7 |
| [cte-command](../replay/cte-command.json) | 2 | 0 | 0 | 4 |  |
| [cte-legacy](../replay/cte-legacy.json) | 2 | 0 | 11 | 11 | #866 11 |
| [cte-nested](../replay/cte-nested.json) | 5 | 0 | 17 | 2 | #866 17 |
| [cte-nonlegacy](../replay/cte-nonlegacy.json) | 3 | 0 | 13 | 8 | #866 13 |
| [decimalArithmeticOperations](../replay/decimalArithmeticOperations.json) | 10 | 0 | 33 | 7 | #866 19, #27 12, SG-12 2 |
| [double-quoted-identifiers](../replay/double-quoted-identifiers.json) | 2 | 0 | 6 | 8 | #866 5, design 1 |
| [double-quoted-identifiers-enabled](../replay/double-quoted-identifiers-enabled.json) | 1 | 0 | 3 | 12 | #866 3 |
| [except](../replay/except.json) | 5 | 0 | 2 | 2 | #866 2 |
| [except-all](../replay/except-all.json) | 14 | 0 | 5 | 0 | #866 4, design 1 |
| [group-by](../replay/group-by.json) | 11 | 0 | 77 | 7 | #866 69, design 8 |
| [group-by-alias](../replay/group-by-alias.json) | 4 | 0 | 24 | 6 | #866 14, design 10 |
| [group-by-all](../replay/group-by-all.json) | 10 | 0 | 18 | 0 | #866 10, design 7, #27 1 |
| [group-by-all-duckdb](../replay/group-by-all-duckdb.json) | 5 | 0 | 4 | 0 | #866 3, design 1 |
| [group-by-ordinal](../replay/group-by-ordinal.json) | 9 | 0 | 22 | 2 | #866 15, design 7 |
| [having](../replay/having.json) | 6 | 0 | 40 | 3 | #866 35, design 5 |
| [inner-join](../replay/inner-join.json) | 1 | 0 | 0 | 0 |  |
| [intersect-all](../replay/intersect-all.json) | 6 | 0 | 4 | 7 | #866 3, design 1 |
| [literals](../replay/literals.json) | 15 | 0 | 42 | 4 | #866 25, design 8, SG-12 7, #1725 2 |
| [natural-join](../replay/natural-join.json) | 8 | 0 | 21 | 1 | #866 10, SG-15 8, design 3 |
| [operators](../replay/operators.json) | 12 | 0 | 57 | 8 | #866 52, SG-12 4, design 1 |
| [order-by](../replay/order-by.json) | 2 | 0 | 23 | 10 | #866 19, design 4 |
| [order-by-alias](../replay/order-by-alias.json) | 3 | 0 | 11 | 3 | #866 10, design 1 |
| [order-by-and-having-on-top-of-aggregate-with-join](../replay/order-by-and-having-on-top-of-aggregate-with-join.json) | 18 | 0 | 80 | 46 | design 80 |
| [order-by-ordinal](../replay/order-by-ordinal.json) | 3 | 0 | 17 | 4 | design 15, #866 2 |
| [parse-query-correctness](../replay/parse-query-correctness.json) | 21 | 0 | 10 | 0 | design 10 |
| [pipe-operators](../replay/pipe-operators.json) | 1 | 0 | 248 | 35 | design 219, #866 29 |
| [postgreSQL__boolean](../replay/postgreSQL__boolean.json) | 3 | 0 | 37 | 31 | #866 37 |
| [postgreSQL__case](../replay/postgreSQL__case.json) | 6 | 0 | 2 | 13 | #866 2 |
| [postgreSQL__comments](../replay/postgreSQL__comments.json) | 5 | 0 | 0 | 1 |  |
| [postgreSQL__create_view](../replay/postgreSQL__create_view.json) | 2 | 0 | 0 | 2 |  |
| [postgreSQL__int4](../replay/postgreSQL__int4.json) | 7 | 0 | 8 | 31 | #866 8 |
| [postgreSQL__join](../replay/postgreSQL__join.json) | 7 | 0 | 31 | 84 | #866 25, design 6 |
| [postgreSQL__numeric](../replay/postgreSQL__numeric.json) | 1 | 0 | 58 | 26 | #866 53, design 4, #27 1 |
| [postgreSQL__select](../replay/postgreSQL__select.json) | 6 | 0 | 5 | 20 | #866 5 |
| [postgreSQL__select_distinct](../replay/postgreSQL__select_distinct.json) | 12 | 0 | 0 | 5 |  |
| [postgreSQL__select_having](../replay/postgreSQL__select_having.json) | 2 | 0 | 8 | 0 | design 5, #866 3 |
| [postgreSQL__select_implicit](../replay/postgreSQL__select_implicit.json) | 2 | 0 | 13 | 11 | design 7, #866 6 |
| [postgreSQL__strings](../replay/postgreSQL__strings.json) | 1 | 0 | 112 | 5 | #866 112 |
| [postgreSQL__text](../replay/postgreSQL__text.json) | 1 | 0 | 32 | 5 | #866 31, design 1 |
| [postgreSQL__union](../replay/postgreSQL__union.json) | 8 | 0 | 28 | 32 | #866 28 |
| [postgreSQL__with](../replay/postgreSQL__with.json) | 6 | 0 | 38 | 21 | #866 22, #320 12, design 4 |
| [predicate-functions](../replay/predicate-functions.json) | 26 | 0 | 63 | 4 | #866 56, design 7 |
| [query_regex_column](../replay/query_regex_column.json) | 2 | 0 | 14 | 12 | design 14 |
| [sql-compatibility-functions](../replay/sql-compatibility-functions.json) | 2 | 0 | 11 | 1 | #866 11 |
| [string-functions](../replay/string-functions.json) | 1 | 0 | 282 | 2 | #866 278, design 4 |
| [typeCoercion__native__caseWhenCoercion](../replay/typeCoercion__native__caseWhenCoercion.json) | 4 | 0 | 140 | 0 | #866 123, #1725 17 |
| [typeCoercion__native__decimalPrecision](../replay/typeCoercion__native__decimalPrecision.json) | 440 | 0 | 704 | 0 | #866 556, #1725 80, #27 68 |
| [typeCoercion__native__ifCoercion](../replay/typeCoercion__native__ifCoercion.json) | 4 | 0 | 140 | 0 | #866 123, #1725 17 |
| [typeCoercion__native__implicitTypeCasts](../replay/typeCoercion__native__implicitTypeCasts.json) | 3 | 0 | 40 | 3 | #866 26, design 12, #27 2 |
| [typeCoercion__native__inConversion](../replay/typeCoercion__native__inConversion.json) | 22 | 0 | 266 | 0 | #866 226, #1725 35, design 5 |
| [typeCoercion__native__promoteStrings](../replay/typeCoercion__native__promoteStrings.json) | 4 | 0 | 311 | 0 | #866 197, design 87, #1725 24, #27 2, SG-12 1 |
| [typeCoercion__native__widenSetOperationTypes](../replay/typeCoercion__native__widenSetOperationTypes.json) | 5 | 0 | 139 | 0 | #866 122, #1725 17 |
| [using-join](../replay/using-join.json) | 11 | 0 | 29 | 0 | design 13, #866 11, SG-15 5 |
| [view-schema-binding](../replay/view-schema-binding.json) | 3 | 0 | 0 | 3 |  |
| [view-schema-binding-config](../replay/view-schema-binding-config.json) | 4 | 0 | 0 | 8 |  |
| [view-schema-compensation](../replay/view-schema-compensation.json) | 2 | 0 | 0 | 8 |  |
| [view-schema-evolution](../replay/view-schema-evolution.json) | 5 | 0 | 0 | 12 |  |
| [view-schema-type-evolution](../replay/view-schema-type-evolution.json) | 2 | 0 | 0 | 8 |  |
<!-- replay:end -->

The golden files run each query once and sort the rows of a query without an
`ORDER BY`, so they cannot show what varies between runs or partitionings
(ties, the order of a sum); the [evidence table](#evidence-fact-by-fact) gives
the reason for each fact with no case.

Reading the tests corrected four facts: `FLOAT / FLOAT` is a `DOUBLE`
([fp32](spark-fp32.json)); under ANSI a string next to a `FLOAT`,
`DOUBLE` or decimal is read as `DOUBLE`
([implicit-casts](spark-implicit-casts.json));
`try_element_at(a, 0)` raises like `element_at`
([try-variants](spark-try-variants.json),
[list-index](spark-list-index.json)); and XML is a built-in source
([io](spark-io.json)).

## Fuzzing the open deviations

`python -m sverify_dev.spark_fuzz` (`python/tools/sverify_dev/spark_fuzz.py`)
runs each open deviation's constructs on random rows that lean on the edges
the fact names (bounds, zeros, NaN, ±inf, NULL, long decimals), under ANSI on
and off, on both paths, and compares each result (its value, its type, or its
error class) with a model of what the fact says. Aggregates run over many
groups with `spark.sql.leafNodeDefaultParallelism` at 1, 2 and 3: Spark scans
a local table in slices of consecutive rows, and the models of the sums,
`avg`, the variances and the covariances follow the fact's algorithm slice by
slice, then merge the partial results in any order. Where the construct has
a DuckDB form, `Rel.eval` (the reference profile of sverify's lift) runs on
the same rows, and the run counts the rows where Spark's value differs from
it. The run writes [fuzz.json](../probes/fuzz.json): per target, the seed, the rows,
the settings, the counts and any findings. It ran on homelab:

```bash
cd python && uv run python -m sverify_dev.spark_fuzz --rows 300 --seed 738
```

The run of 2026-11-05 (Spark 4.3.0, Java 21.0.12, Linux x86-64) checked
145,610 results over 44 targets, which cover the 36 open deviations, and
every one came out as its fact says. `--dry` runs the models alone, without
Spark. The fuzzing corrected four facts first:

- `-x` of a decimal past 34 digits rounds half to even (`DECIMAL128`), and
  `abs` rounds only a negative value
  ([decimal-negate](spark-decimal-negate.json),
  [SP-1](../../../docs/upstream/bugs/SP-1.json)); `0 - x` keeps the scale only up to
  6, so the workaround SP-1 proposes loses a digit past it;
- `pmod` on doubles adds the divisor only to a negative remainder
  ([double-modulus](spark-double-modulus.json));
- `power(±1, ±inf)` and `power(1, NaN)` are NaN, `StrictMath.pow`'s rule
  ([math-domain](spark-math-domain.json));
- decimal text with more than 38 integer digits raises
  `NUMERIC_OUT_OF_SUPPORTED_RANGE` ([exec-size-limits](spark-exec-size-limits.json)).

A fact's `fuzz` check names its targets in [fuzz.json](../probes/fuzz.json). Where a
target covers only some of a row's types (`DOUBLE` and not `FLOAT`, `BIGINT`
and not the narrower integers), the row keeps `probe` for the others.

## The Spark diff, as a table

How Spark 4.3.0 compares with the reference, option by option, under ANSI
mode; the ANSI-off behaviour follows in the same cell. "Native" means
Spark's own SQL gives the reference result.

| Function (types) | Option | Reference | Spark | Fact |
|---|---|---|---|---|
| `add` `subtract` `multiply` `negate` (`i8`…`i64`) | `overflow` | `ERROR` | native at every width; off: wraps | [int-arith](spark-int-arith.json) |
| `abs` (`i8`…`i64`) | `overflow` | `ERROR` | native; off: `abs(MIN)` is `MIN` | [int-abs](spark-int-abs.json) |
| `power` (integers) | `overflow`, negative exponent | `ERROR` | no integer power: a `DOUBLE` result, never raises | [int-pow](spark-int-pow.json) |
| `divide` (`i8`…`i64`) | rounding | truncate | `div` truncates, but returns `BIGINT` at every width | [int-divide](spark-int-divide.json) |
| | `on_division_by_zero` | `ERROR` | native; off: NULL | |
| | `overflow` (`MIN / -1`) | `ERROR` | native at `i64`; none below (a `BIGINT` result) | |
| `modulus` (`i8`…`i64`) | `division_type`, zero divisor, `MIN % -1` | `TRUNCATE`, `ERROR`, 0 | native; `pmod` floors; off: NULL for zero | [int-modulus](spark-int-modulus.json) |
| `shift_left`, `shift_right` | range (ST-1) | drop bits, raise outside `[0, width)` | Java's shifts: count modulo 32 or 64, `i8`/`i16` promoted to `INT` | [int-shift](spark-int-shift.json) |
| `sum` (`i8`…`i64`) | `overflow` | `ERROR` on the total | `BIGINT` result; raises on a 64-bit partial sum, by order and partitioning; off: wraps | [sum-int](spark-sum-int.json) |
| `sum`, `avg` (all) | no values | NULL | native | sum-int, [sum-double](spark-sum-double.json) |
| `avg` (integers) | `avg_int_result` | the declared type | `DOUBLE`, summed in double | [avg-int](spark-avg-int.json) |
| decimals | result type, `decimal_rescale`, `overflow` | the YAML's, `TIE_AWAY_FROM_ZERO`, `ERROR` | native; off: NULL on overflow | [decimal-arith](spark-decimal-arith.json) |
| `negate`, `abs` (decimals) | | exact | rounds past 34 digits half to even, raises at 10³⁸ - 1 ([SP-1](../../../docs/upstream/bugs/SP-1.json)) | [decimal-negate](spark-decimal-negate.json) |
| `add` `subtract` `multiply` (`fp32`, `fp64`) | `rounding` | `TIE_TO_EVEN` | native | [double-arith](spark-double-arith.json) |
| | `nan_creation`, `float_overflow` | raise | NaN, `±inf`, in both modes | |
| `divide` (`fp32`, `fp64`) | `on_division_by_zero` | `ERROR` | native; off: NULL, never `±inf` | [double-divide](spark-double-divide.json) |
| | `nan_creation` (`inf / inf`) | raise | NaN | |
| `modulus` (`fp64`) | | `fmod`, zero divisor raises | native but the zero's sign; off: NULL for zero | [double-modulus](spark-double-modulus.json) |
| doubles | `zero_sign` | `ONE_ZERO` | two zeros in arithmetic; a `-0.0` literal is a decimal 0.0 | [zero-sign](spark-zero-sign.json) |
| `sqrt`, `asin`, `acos`, `power`, trig of ±inf | `on_domain_error` | `ERROR` | NaN | [math-domain](spark-math-domain.json) |
| `ln`, `log10`, `log2`, `logb` | `on_domain_error`, `on_log_zero` | `ERROR` | NULL for x ≤ 0 ([ST-16](../../../docs/upstream/bugs/ST-16.json)) | math-domain |
| `atan2` | `(0, 0)` (ST-2) | raise | 0; the zeros' signs dropped | math-domain |
| elementary functions | last bits | the platform's libm | `StrictMath` for exp, logs, `pow`; `Math` for the rest; `log2` two roundings | [elem-rounding](spark-elem-rounding.json) |
| `round` | `rounding` | `TIE_AWAY_FROM_ZERO` | native | [round](spark-round.json) |
| `round` to `d` digits | | on the binary value | on the shortest decimal text: `round(2.675, 2)` is 2.68 | round |
| `floor`, `ceil` (`fp64`) | | a double | `BIGINT`; ±inf raises, NaN is 0 ([SP-5](../../../docs/upstream/bugs/SP-5.json)) | round |
| `fp32` arithmetic | | refused (#417) | native single precision; aggregates and math functions widen | [fp32](spark-fp32.json) |
| `sum`, `avg` (`fp64`) | `sum_order` | any order, within #85's bound | in arrival order per partition, merged by task | [sum-double](spark-sum-double.json), [avg-double](spark-avg-double.json) |
| `sum`, `avg`, `variance` over ±inf, NaN | `nan_creation` | raise | NaN, `±inf` | [nonfinite-aggregates](spark-nonfinite-aggregates.json) |
| `variance`, `std_dev`, `covar_*`, `corr` | `stat_algo`, `stat_degenerate` | generic properties; NULL for degenerate cases | Welford, Chan merge; NULL for one value or pair (NaN under a legacy setting) | [var-stddev](spark-var-stddev.json), [covar](spark-covar.json), [corr](spark-corr.json) |
| `quantile_cont`, `median` | `quantile_interp` | any double between neighbours | linear at (n - 1)·p | [quantile](spark-quantile.json) |
| `quantile_disc` | | a value of the input's type | the value, as a `DOUBLE` | quantile |

### NULLs, NaN and order

| Function (types) | Option | Reference | Spark | Fact |
|---|---|---|---|---|
| `equal`, grouping, `DISTINCT`, joins (`fp64`) | `nan_equality` | `NAN_IS_NAN` | native; every NaN normalised in keys | [nan-equality](spark-nan-equality.json) |
| `lt`, sorts, `max`, `greatest`, quantiles | `nan_order` | `GREATEST` | native | [nan-order](spark-nan-order.json) |
| `equal`, sorts, grouping, `min`, `max` (`fp64`) | `zero_sign` | `ONE_ZERO` | equal; grouping normalises to 0.0; `min`, `max`, sorts keep the first zero | [zero-order](spark-zero-order.json) |
| doubles | `nan_kind` | `ONE_NAN` | the sign survives `-x`; created NaN negative on x86-64 | [nan-sign](spark-nan-sign.json) |
| sort key | `null_order` | as the key states | `NULLS FIRST` ascending, `NULLS LAST` descending by default; both honoured | [null-order](spark-null-order.json) |
| sort, `fetch` | `tie_order` | any order | ties in partition order, varying between runs | [sort-stability](spark-sort-stability.json) |
| sort key | `clustered` | equal keys adjacent | `CLUSTER BY` | [clustered](spark-clustered.json) |
| `lt`, sorts, `greatest`, `least` (strings, booleans) | | code point order; `false < true` | native (UTF-8 bytes, `UTF8_BINARY`) | [string-order](spark-string-order.json) |
| `aggregate` keys, joins | NULL keys | one group; `=` skips NULL | native; `<=>`, `IS NOT DISTINCT FROM` | [null-keys](spark-null-keys.json) |
| `and`, `or`, `not`, `bool_and`, `bool_or` | | Kleene; aggregates skip NULLs | native | [kleene](spark-kleene.json) |
| `first`, `last`, `mode`, `arg_min`, `arg_max` | `tie_pick` | any row | arrival order; `mode` any of a tie | [first-last](spark-first-last.json) |
| `string_agg`, `array_agg` | `tie_order` | any order | arrival order; `WITHIN GROUP` sorts, a window's frame comes in its order | first-last, [string-agg](spark-string-agg.json) |
| `rank`, `ntile`, `percent_rank`, `cume_dist` | `ntile_spread`, `tie_order` | SQL's; NULLs ranked | native | [rank](spark-rank.json) |
| `lag`, `first_value`, windowed sums | frame, `tie_order` | the window's | SQL's default frame, native | [window-values](spark-window-values.json) |
| `UNION`, `INTERSECT`, `EXCEPT` | | NULLs equal | native, `ALL` forms too | [set-operations](spark-set-operations.json) |

### Strings, dates, casts and lists

| Function (types) | Option | Reference | Spark | Fact |
|---|---|---|---|---|
| `upper`, `lower` | `char_set` | `UTF8`, full mappings | native, in the JVM's default locale | [case](spark-case.json) |
| `like`, `starts_with`, `strpos`, `replace` | `case_sensitivity` | `CASE_SENSITIVE` | native | [match-functions](spark-match-functions.json) |
| `substring` | `negative_start` | `WRAP_FROM_END`, 1-based | native but a start of 0, which reads as 1 | [substring](spark-substring.json) |
| | `substring_range` | raise outside `[-2³², 2³²)` | `INT` positions: raise from 2³¹ on; off: wrap | [substring-range](spark-substring-range.json) |
| `strpos` | `string_positions` | 1-based characters, 0 when absent | native (`instr`) | [strpos](spark-strpos.json) |
| `character_length`, `reverse`, `btrim` | | code points; spaces | native | [string-plain](spark-string-plain.json) |
| `str_concat` | `null_handling` | `ACCEPT_NULLS` | native; `concat_ws` skips NULLs | [concat](spark-concat.json) |
| `regexp_extract`, `regexp_replace` | `regex_dialect` | RE2; `''` without a match | `java.util.regex`, ASCII classes, `$1`; `''` without a match | [regex](spark-regex.json) |
| `md5`, `sha256` | `digests` | hex of the UTF-8 bytes | native (`sha2(s, 256)`) | [digests](spark-digests.json) |
| date and timestamp arithmetic | `date_range` | raise outside 0001 … 9999 | computes past them; `date_add` wraps at 2³¹ days ([SP-2](../../../docs/upstream/bugs/SP-2.json)); a bare `long overflow` at the end of the timestamp range ([SP-3](../../../docs/upstream/bugs/SP-3.json)) | [date-range](spark-date-range.json) |
| `TIME ± INTERVAL` | `time_interval_months` | refused | `TIME` off by default; with it, raises past midnight | [time-type](spark-time-type.json) |
| timestamps | precision | microseconds | native | [timestamp-precision](spark-timestamp-precision.json) |
| time zones | | outside the model | session zone; gaps forward, overlaps earlier | [time-zones](spark-time-zones.json) |
| `date_part`, `date_trunc` | `week_numbering` | ISO weeks, floor before 1970 | native; `dayofweek` counts from Sunday | [week-parts](spark-week-parts.json) |
| `cast` `fp64` → integer | `float_to_int`, `cast_failure` | `TRUNCATE`, raise | native; off: saturate (`INT`, `BIGINT`) or wrap | [cast-double-to-int](spark-cast-double-to-int.json) |
| `cast` from and to strings | parsing, formatting | the reference's rules | lenient parsing (trims, hex floats, `1.5d`); Java's double text | [cast-string](spark-cast-string.json) |
| `cast` with `RETURN_NULL` | `try_variants` | NULL on failure | `try_cast`, and `try_*` for arithmetic | [try-variants](spark-try-variants.json) |
| `<` and sorts of lists | `list_null_order` | NULL in `<`, `GREATEST` in sorts | a NULL element lowest in both | [list-order](spark-list-order.json) |
| `list_extract` | indexing | 1-based | `element_at` 1-based, 0 raises; `[]` 0-based | [list-index](spark-list-index.json) |
| `=` on structs and lists | | structural, NULLs equal | native | [nested-equality](spark-nested-equality.json) |
| `UNNEST` | NULL and empty lists | no row | native (`explode`) | [explode](spark-explode.json) |

### Execution, frontend and I/O

| Construct | Option | Reference | Spark | Fact |
|---|---|---|---|---|
| `CASE`, `AND`, filters | `evaluation_order` | a branch sees only its rows | `CASE`, `IF`, `COALESCE` lazy; `AND`, `OR` short-circuit left to right; pushdown only removes raises | [exec-evaluation-order](spark-exec-evaluation-order.json) |
| extra raises | `raise_set` | D2 | `INT` positions, ANSI string coercion, `element_at(…, 0)`, regexes, week patterns; two errors without a class | [raise-set](spark-raise-set.json) |
| settings | | none | ANSI, timestamp type, time zone, legacy statistics, decimal precision loss, `TIME`, the JVM locale | [exec-settings](spark-exec-settings.json) |
| parallelism | | bags; open orders | double sums, `BIGINT` sum overflow, `first`, ties vary with partitioning | [exec-parallel](spark-exec-parallel.json) |
| platform | | black-box libm, one NaN | `Math` intrinsics, NaN sign, locale | [exec-platform](spark-exec-platform.json) |
| sizes | | decimals to 38 digits | decimals to 38; strings and arrays below 2³¹ | [exec-size-limits](spark-exec-size-limits.json) |
| streaming | | none | batch only | [exec-streaming-fallback](spark-exec-streaming-fallback.json) |
| types | names, implicit casts, literals | explicit in the plan | Spark's names; ANSI precedence; `INT` literals, `1.5` a decimal | [type-names](spark-type-names.json), [implicit-casts](spark-implicit-casts.json), [literal-types](spark-literal-types.json) |
| I/O | formats, object stores, catalogs | outside the plan | Parquet, ORC, CSV, JSON, Avro; Hadoop connectors; catalog plugins | [io](spark-io.json) |

## Evidence, fact by fact

The strongest check behind each fact (`evidence`, in the order docs < source
< engine_test < probe < fuzz < proof), the cases of Spark's tests it links,
and for an open deviation the fuzzed results that came out as it says. The table
is written from the facts and from [fuzz.json](../probes/fuzz.json) on main.

<!-- evidence:start -->
Of the 121 facts, 82 on probe, 37 on fuzz, 1 on source, 1 on engine_test; 59 link cases of Spark's tests.

| Fact | Status | Evidence | Spark's tests | Fuzz |
|---|---|---|---|---|
| [avg-double](spark-avg-double.json) | open | fuzz | 4 cases | 2880 of 2880 |
| [avg-int](spark-avg-int.json) | open | fuzz | 6 cases | 164 of 164 |
| [bigint-to-double](spark-bigint-to-double.json) | no-finding | probe | none | — |
| [calendar-range](spark-calendar-range.json) | shimmed | probe | none | — |
| [case](spark-case.json) | no-finding | probe | 2 cases | — |
| [case-collated](spark-case-collated.json) | workaround | probe | none | — |
| [cast-decimal](spark-cast-decimal.json) | no-finding | probe | none | — |
| [cast-double-to-int](spark-cast-double-to-int.json) | no-finding | probe | 7 cases | — |
| [cast-int-narrow](spark-cast-int-narrow.json) | no-finding | probe | none | — |
| [cast-string](spark-cast-string.json) | open | fuzz | 12 cases | 4962 of 4962 |
| [clustered](spark-clustered.json) | no-finding | probe | none | — |
| [collect-empty](spark-collect-empty.json) | shimmed | probe | none | — |
| [concat](spark-concat.json) | no-finding | probe | 3 cases | — |
| [corr](spark-corr.json) | open | fuzz | 5 cases | 204 of 204 |
| [covar](spark-covar.json) | open | fuzz | 2 cases | 408 of 408 |
| [current-timestamp-per-query](spark-current-timestamp-per-query.json) | no-finding | probe | none | — |
| [date-range](spark-date-range.json) | open | fuzz | 8 cases | 3360 of 3360 |
| [decimal-arith](spark-decimal-arith.json) | no-finding | probe | 10 cases | — |
| [decimal-compare-scale](spark-decimal-compare-scale.json) | shimmed | probe | none | — |
| [decimal-div-rendering](spark-decimal-div-rendering.json) | shimmed | probe | none | — |
| [decimal-int-literal-digits](spark-decimal-int-literal-digits.json) | decided | probe | none | — |
| [decimal-modulus](spark-decimal-modulus.json) | no-finding | probe | none | — |
| [decimal-negate](spark-decimal-negate.json) | shimmed | fuzz | none | 7084 of 7084 |
| [decimal-to-double](spark-decimal-to-double.json) | no-finding | probe | none | — |
| [digests](spark-digests.json) | no-finding | probe | none | — |
| [double-arith](spark-double-arith.json) | open | fuzz | 3 cases | 3600 of 3600 |
| [double-divide](spark-double-divide.json) | open | fuzz | 7 cases | 1200 of 1200 |
| [double-modulus](spark-double-modulus.json) | open | fuzz | none | 2380 of 2380 |
| [double-to-decimal](spark-double-to-decimal.json) | shimmed | probe | none | — |
| [elem-rounding](spark-elem-rounding.json) | open | fuzz | 5 cases | 12000 of 12000 |
| [exec-cte-inlined](spark-exec-cte-inlined.json) | open | probe | none | — |
| [exec-evaluation-order](spark-exec-evaluation-order.json) | no-finding | probe | 5 cases | — |
| [exec-parallel](spark-exec-parallel.json) | open | fuzz | none | 3902 of 3902 |
| [exec-parser-cache](spark-exec-parser-cache.json) | shimmed | probe | none | — |
| [exec-parser-depth](spark-exec-parser-depth.json) | open | probe | none | — |
| [exec-platform](spark-exec-platform.json) | open | fuzz | 1 cases | 16800 of 16800 |
| [exec-settings](spark-exec-settings.json) | open | fuzz | 7 cases | 17942 of 17942 |
| [exec-size-limits](spark-exec-size-limits.json) | open | fuzz | 3 cases | 964 of 964 |
| [exec-streaming-fallback](spark-exec-streaming-fallback.json) | no-finding | source | none | — |
| [explode](spark-explode.json) | no-finding | probe | 12 cases | — |
| [first-last](spark-first-last.json) | no-finding | probe | 7 cases | — |
| [first-last-rendering](spark-first-last-rendering.json) | shimmed | probe | none | — |
| [float-keys](spark-float-keys.json) | no-finding | probe | none | — |
| [float-power-atan2](spark-float-power-atan2.json) | no-finding | probe | none | — |
| [float-round-floor](spark-float-round-floor.json) | shimmed | probe | none | — |
| [floor-ceil-bigint](spark-floor-ceil-bigint.json) | shimmed | probe | none | — |
| [floor-remainder](spark-floor-remainder.json) | no-finding | probe | none | — |
| [fp32](spark-fp32.json) | open | fuzz | 6 cases | 5970 of 5970 |
| [guarded-chain-no-inlining](spark-guarded-chain-no-inlining.json) | no-finding | probe | none | — |
| [guarded-column-lazy](spark-guarded-column-lazy.json) | no-finding | probe | none | — |
| [ieee-arith-linux-x86-64](spark-ieee-arith-linux-x86-64.json) | no-finding | probe | none | — |
| [ieee-arith-macos-arm64](spark-ieee-arith-macos-arm64.json) | no-finding | probe | none | — |
| [implicit-casts](spark-implicit-casts.json) | no-finding | probe | 11 cases | — |
| [int-abs](spark-int-abs.json) | no-finding | probe | 1 cases | — |
| [int-arith](spark-int-arith.json) | no-finding | probe | 8 cases | — |
| [int-divide](spark-int-divide.json) | open | fuzz | 8 cases | 9594 of 9594 |
| [int-modulus](spark-int-modulus.json) | no-finding | probe | 6 cases | — |
| [int-pow](spark-int-pow.json) | open | fuzz | none | 1200 of 1200 |
| [int-shift](spark-int-shift.json) | open | fuzz | 5 cases | 14400 of 14400 |
| [io](spark-io.json) | no-finding | engine_test | 6 cases | — |
| [is-null](spark-is-null.json) | no-finding | probe | none | — |
| [kleene](spark-kleene.json) | no-finding | probe | 9 cases | — |
| [limb-split](spark-limb-split.json) | no-finding | probe | none | — |
| [list-constructor](spark-list-constructor.json) | no-finding | probe | none | — |
| [list-index](spark-list-index.json) | open | fuzz | 13 cases | 6326 of 6326 |
| [list-order](spark-list-order.json) | open | fuzz | 1 cases | 8400 of 8400 |
| [literal-sign](spark-literal-sign.json) | no-finding | probe | none | — |
| [literal-types](spark-literal-types.json) | no-finding | probe | 10 cases | — |
| [match-functions](spark-match-functions.json) | no-finding | probe | 6 cases | — |
| [math-domain](spark-math-domain.json) | open | fuzz | none | 10800 of 10800 |
| [mode](spark-mode.json) | open | fuzz | none | — |
| [nan-equality](spark-nan-equality.json) | no-finding | probe | 3 cases | — |
| [nan-is-null](spark-nan-is-null.json) | no-finding | probe | none | — |
| [nan-order](spark-nan-order.json) | no-finding | probe | 3 cases | — |
| [nan-sign](spark-nan-sign.json) | open | fuzz | none | 4800 of 4800 |
| [negated-nan-literal](spark-negated-nan-literal.json) | no-finding | probe | none | — |
| [nested-equality](spark-nested-equality.json) | no-finding | probe | 2 cases | — |
| [nested-float-compare](spark-nested-float-compare.json) | no-finding | probe | none | — |
| [nonfinite-aggregates](spark-nonfinite-aggregates.json) | open | fuzz | 5 cases | 820 of 820 |
| [null-keys](spark-null-keys.json) | no-finding | probe | 4 cases | — |
| [null-order](spark-null-order.json) | no-finding | probe | 5 cases | — |
| [opaque-carry](spark-opaque-carry.json) | decided | probe | none | — |
| [quantile](spark-quantile.json) | open | fuzz | 5 cases | 2244 of 2244 |
| [raise-set](spark-raise-set.json) | open | fuzz | 13 cases | 25384 of 25384 |
| [rank](spark-rank.json) | no-finding | probe | 7 cases | — |
| [regex](spark-regex.json) | open | fuzz | 6 cases | 3600 of 3600 |
| [repeat-count](spark-repeat-count.json) | open | probe | none | — |
| [repeat-nonpositive](spark-repeat-nonpositive.json) | no-finding | probe | none | — |
| [round](spark-round.json) | open | fuzz | 7 cases | 11956 of 11956 |
| [set-operations](spark-set-operations.json) | no-finding | probe | 7 cases | — |
| [sort-stability](spark-sort-stability.json) | no-finding | probe | none | — |
| [sorted-pick-rendering](spark-sorted-pick-rendering.json) | shimmed | probe | none | — |
| [string-agg](spark-string-agg.json) | no-finding | probe | none | — |
| [string-order](spark-string-order.json) | no-finding | probe | none | — |
| [string-plain](spark-string-plain.json) | no-finding | probe | 5 cases | — |
| [strpos](spark-strpos.json) | no-finding | probe | 14 cases | — |
| [struct-cast-by-position](spark-struct-cast-by-position.json) | open | probe | none | — |
| [substring](spark-substring.json) | open | fuzz | 4 cases | 1200 of 1200 |
| [substring-range](spark-substring-range.json) | open | fuzz | 2 cases | 794 of 794 |
| [sum-decimal](spark-sum-decimal.json) | open | probe | none | — |
| [sum-double](spark-sum-double.json) | open | fuzz | 2 cases | 2880 of 2880 |
| [sum-int](spark-sum-int.json) | open | fuzz | 7 cases | 1022 of 1022 |
| [sum-negative-zero](spark-sum-negative-zero.json) | no-finding | probe | none | — |
| [temporal-micros](spark-temporal-micros.json) | no-finding | probe | none | — |
| [temporal-renderings](spark-temporal-renderings.json) | shimmed | probe | none | — |
| [time-type](spark-time-type.json) | no-finding | probe | 2 cases | — |
| [time-zones](spark-time-zones.json) | no-finding | probe | 4 cases | — |
| [timestamp-precision](spark-timestamp-precision.json) | no-finding | probe | 10 cases | — |
| [timestamp-session-zone](spark-timestamp-session-zone.json) | no-finding | probe | none | — |
| [try-variants](spark-try-variants.json) | open | fuzz | 13 cases | 7200 of 7200 |
| [type-names](spark-type-names.json) | no-finding | probe | 9 cases | — |
| [ulp-libm](spark-ulp-libm.json) | open | probe | none | — |
| [unary-zero-sign](spark-unary-zero-sign.json) | no-finding | probe | none | — |
| [unread-raise-skipped](spark-unread-raise-skipped.json) | workaround | probe | none | — |
| [var-pop-one-nan](spark-var-pop-one-nan.json) | no-finding | probe | none | — |
| [var-stddev](spark-var-stddev.json) | open | fuzz | 6 cases | 1440 of 1440 |
| [week-parts](spark-week-parts.json) | no-finding | probe | 10 cases | — |
| [window-agg](spark-window-agg.json) | no-finding | probe | none | — |
| [window-values](spark-window-values.json) | no-finding | probe | 7 cases | — |
| [zero-order](spark-zero-order.json) | open | fuzz | none | 5784 of 5784 |
| [zero-sign](spark-zero-sign.json) | open | fuzz | 2 cases | 7042 of 7042 |
<!-- evidence:end -->
