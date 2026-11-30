# Upstream report

<!-- Generated from `bugs/*.json` by `python -m sverify_dev.bugs --write`. -->

Sverify's upstream ledger holds 143 entries ([README](README.md)). 44 are bugs to report: each reproduces on the version named, and no upstream issue reports it. Each entry has the repro, what was searched and how sverify handles it. The `upstream-report` skill drafts the issue.

## To report

| Entry | Project | What goes wrong | Reproduces on |
|---|---|---|---|
| [DD-6](bugs/DD-6.json) | DuckDB | `least` and `greatest` on `FLOAT` turn `-0.0` into `+0.0` and drop a NaN's sign | duckdb 2.0.0, duckdb main d4eea3f208 (2026-11-07) |
| [DD-8](bugs/DD-8.json) | DuckDB | Docs: `%` on `FLOAT` and `DOUBLE` by zero gives NaN, where the page says it raises | duckdb 2.0.0, duckdb-web main cab31bd0 (2026-11-07) |
| [DD-9](bugs/DD-9.json) | DuckDB | Docs: the `pow` and `**` examples show integers, and the result is always `DOUBLE` | duckdb 2.0.0, duckdb-web main cab31bd0 (2026-11-07) |
| [DD-12](bugs/DD-12.json) | DuckDB | iceberg_scan fails with "Invalid Avro file block count or size" on a table whose snapshot has no manifests | duckdb 2.0.1 (2026-11-22) |
| [DD-13](bugs/DD-13.json) | DuckDB | `quantile_cont` and `median` of a DECIMAL interpolate in doubles: the result can lie outside both inputs | duckdb 2.0.1 (2026-11-29) |
| [DD-14](bugs/DD-14.json) | DuckDB | Docs: `contains` is said not to support collations, but it applies a `NOCASE` collation | duckdb 2.0.1 (2026-11-29) |
| [DD-16](bugs/DD-16.json) | DuckDB | A cast of a date-only string with a trailing space to TIMESTAMP fails, though DATE and full timestamps accept it | duckdb 2.0.1 (2026-11-29) |
| [DD-24](bugs/DD-24.json) | DuckDB | A raising filter pushed into one join input raises even when the other input is empty and the join returns no rows | duckdb 2.0.1 (2026-11-29) |
| [PL-5](bugs/PL-5.json) | Polars | Streaming `cov` and `corr` of `Decimal` columns raise; the in-memory engine computes them | polars 2.2.0 (2026-11-30) |
| [PL-6](bugs/PL-6.json) | Polars | CSE hoists a strict cast that two `when/then` branches share onto every row | polars 2.2.0 (2026-11-30) |
| [PL-8](bugs/PL-8.json) | Polars | Docs: float division by a literal or one-row divisor does not follow IEEE 754 as documented | polars 2.2.0 (2026-11-30) |
| [PL-9](bugs/PL-9.json) | Polars | Docs: `round`'s `half_` modes do not round to the nearest value (2.675 gives 2.68) | polars 2.2.0 (2026-11-30) |
| [PL-10](bugs/PL-10.json) | Polars | Docs: `nan_max` and `nan_min` describe numpy's `nanmax` and `nanmin` backwards | polars 2.2.0 (2026-11-30) |
| [PL-11](bugs/PL-11.json) | Polars | Docs: `quantile` says it returns f64, and a `Float32` input stays `Float32` | polars 2.2.0 (2026-11-30) |
| [PL-12](bugs/PL-12.json) | Polars | Docs: `list.get` says an out-of-bounds index gives None, and by default it raises | polars 2.2.0 (2026-11-30) |
| [SP-3](bugs/SP-3.json) | Spark | Timestamp plus interval past the range raises a bare `ArithmeticException`, no error class | pyspark 4.3.0 (2026-11-07) |
| [SP-4](bugs/SP-4.json) | Spark | An invalid constant regex raises an error class interpreted, a bare exception through codegen | pyspark 4.3.0 (2026-11-07) |
| [SP-5](bugs/SP-5.json) | Spark | ANSI mode: `floor` and `ceil` of NaN return 0 | pyspark 4.3.0 (2026-11-07) |
| [SP-6](bugs/SP-6.json) | Spark | `to_timestamp` past the microsecond range raises a bare `ArithmeticException` | pyspark 4.3.0 (2026-11-07) |
| [SP-7](bugs/SP-7.json) | Spark | `TIMESTAMP_SECONDS` of a decimal with more than six fractional digits raises a bare `Rounding necessary` | pyspark 4.3.0 (2026-11-07) |
| [SP-9](bugs/SP-9.json) | Spark | `upper` and `lower` of a UTF8_BINARY string follow the JVM's default locale | pyspark 4.3.0, openjdk 21.0.13 (2026-11-18) |
| [SP-10](bugs/SP-10.json) | Spark | ANSI `CAST` and `try_cast` of the double 2^63 to `BIGINT` give 9223372036854775807 instead of raising or NULL | pyspark 4.3.0, openjdk 21 (2026-11-29) |
| [SP-11](bugs/SP-11.json) | Spark | Decimal comparisons whose common type passes 38 digits round an operand: `2 = 1.5` is true | pyspark 4.3.0, openjdk 21 (2026-11-29) |
| [SG-8](bugs/SG-8.json) | SQLGlot | DuckDB: `INTERVAL '1 day ago'` loses `ago` and reads as a positive interval | sqlglot 30.30.0, sqlglot main b99f5d58b1 (2026-11-07) |
| [SG-9](bugs/SG-9.json) | SQLGlot | DuckDB: `agg(x) EXPORT_STATE` parses as the column alias `EXPORT_STATE` | sqlglot 30.30.0, sqlglot main b99f5d58b1 (2026-11-07) |
| [IB-1](bugs/IB-1.json) | Ibis | Every `execute()` warns: Ibis reads pandas's deprecated `future.infer_string` | ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0, pandas 3.1.1 (2026-11-07) |
| [IB-2](bugs/IB-2.json) | Ibis | DuckDB: `time.truncate()` compiles to `DATE_TRUNC` of a `TIME`, which fails to bind | ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0 (2026-11-07) |
| [IB-3](bugs/IB-3.json) | Ibis | DuckDB: `argmin` and `argmax` of a group whose keys are all NULL return a value | ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0 (2026-11-07) |
| [IB-4](bugs/IB-4.json) | Ibis | A negative `following` or `preceding` writes `-1 following`, which DuckDB refuses | ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0 (2026-11-07) |
| [IB-10](bugs/IB-10.json) | Ibis | Ibis's Polars backend: `replace` replaces only the first occurrence | ibis-framework 12.0.0, duckdb 2.0.1, polars 2.1.0 (2026-11-29) |
| [IB-11](bugs/IB-11.json) | Ibis | Ibis's Polars backend: `difference(distinct=False)` drops every copy of a matched row | ibis-framework 12.0.0, duckdb 2.0.1, polars 2.1.0 (2026-11-29) |
| [IB-12](bugs/IB-12.json) | Ibis | Ibis's DuckDB type parser reads `DECIMAL(p)` with scale 3, where DuckDB means scale 0 | ibis-framework 12.0.0, duckdb 2.0.1 (2026-11-29) |
| [IB-14](bugs/IB-14.json) | Ibis | Compiling an expression with an unbound `ibis.param` raises a bare `KeyError` | ibis-framework 12.0.0 (2026-11-29) |
| [IB-15](bugs/IB-15.json) | Ibis | Ibis's DuckDB SQL for `date - date` is a day count, typed as an interval, so comparing it with an interval fails | ibis-framework 12.0.0, duckdb 2.0.1 (2026-11-29) |
| [DL-2](bugs/DL-2.json) | delta-rs | `history()` after `load_as_version` lists the latest commits, numbered from the loaded version | deltalake 1.6.6, delta-rs main ca279b73 (2026-11-07) |
| [DL-3](bugs/DL-3.json) | delta-rs | `DeltaTable.to_pyarrow_table()` and `to_pyarrow_dataset()` read every column of a column-mapped table as NULL | deltalake 1.6.6, pyarrow 26.0.1 (2026-11-18) |
| [DF-15](bugs/DF-15.json) | DataFusion | Grouped `MIN` of `+inf` values is `f64::MAX`, and grouped `MAX` skips a NaN that ungrouped `MAX` returns | datafusion 55.0.0 (2026-11-08) |
| [DF-17](bugs/DF-17.json) | DataFusion | `date_trunc` to a month fails on a microsecond timestamp outside ±2⁶³ ns | datafusion 55.0.0 (2026-11-08) |
| [DF-19](bugs/DF-19.json) | DataFusion | The Substrait consumer takes an equality of two columns of one join input for a join key | datafusion 55.0.0 (2026-11-08) |
| [DF-20](bugs/DF-20.json) | DataFusion | The Substrait consumer has no `ListElement` reference | datafusion 55.0.0 (2026-11-08) |
| [DF-21](bugs/DF-21.json) | DataFusion | The Substrait consumer does not know Substrait's `variance` and `std_dev` | datafusion 55.0.0 (2026-11-08) |
| [ST-13](bugs/ST-13.json) | Substrait | Thirteen test cases expect values their inputs do not give (`variance`, `std_dev`, `multiply`, `shift_left`) | substrait main ecb826b53abd (2026-11-07) |
| [ST-14](bugs/ST-14.json) | Substrait | Four `logb` test cases read the base first, and the YAML defines `logb(x, b)` | substrait main ecb826b53abd (2026-11-07) |
| [ST-15](bugs/ST-15.json) | Substrait | Forty-five test cases state an option or value their function's YAML does not have | substrait main ecb826b53abd (2026-11-07) |

## To comment on

An open upstream issue covers these; the case is worth a comment there.

| Entry | Project | Issue |
|---|---|---|
| [DD-22](bugs/DD-22.json) | DuckDB | [duckdb/unity_catalog#48](https://github.com/duckdb/unity_catalog/issues/48) |
| [PL-1](bugs/PL-1.json) | Polars | [pola-rs/polars#30398](https://github.com/pola-rs/polars/issues/30398) |
| [PL-2](bugs/PL-2.json) | Polars | [pola-rs/polars#25742](https://github.com/pola-rs/polars/issues/25742) |
| [PL-16](bugs/PL-16.json) | Polars | [pola-rs/polars#25491](https://github.com/pola-rs/polars/issues/25491) |
| [PL-18](bugs/PL-18.json) | Polars | [pola-rs/polars#22435](https://github.com/pola-rs/polars/issues/22435) |
| [IB-7](bugs/IB-7.json) | Ibis | [ibis-project/ibis#12038](https://github.com/ibis-project/ibis/pull/12038) |
| [IB-8](bugs/IB-8.json) | Ibis | [ibis-project/ibis#10029](https://github.com/ibis-project/ibis/issues/10029) |
| [IB-9](bugs/IB-9.json) | Ibis | [ibis-project/ibis#12240](https://github.com/ibis-project/ibis/pull/12240) |
| [IB-13](bugs/IB-13.json) | Ibis | [ibis-project/ibis#11311](https://github.com/ibis-project/ibis/pull/11311) |
| [DL-4](bugs/DL-4.json) | delta-rs | [delta-io/delta-rs#4991](https://github.com/delta-io/delta-rs/issues/4991) |
| [DF-13](bugs/DF-13.json) | DataFusion | [apache/datafusion#26138](https://github.com/apache/datafusion/issues/26138) |
| [DF-14](bugs/DF-14.json) | DataFusion | [apache/datafusion#3520](https://github.com/apache/datafusion/issues/3520) |
| [DF-16](bugs/DF-16.json) | DataFusion | [apache/datafusion#26222](https://github.com/apache/datafusion/issues/26222) |
| [ST-19](bugs/ST-19.json) | Substrait | [substrait-io/substrait-validator#608](https://github.com/substrait-io/substrait-validator/issues/608) |

## Filed and fixed

What was reported upstream and where it stands, with how sverify handles each.

| Entry | Project | Status | Upstream | Fixed in | How sverify handles it |
|---|---|---|---|---|---|
| [DD-1](bugs/DD-1.json) | DuckDB | fixed upstream | [duckdb/duckdb#25113](https://github.com/duckdb/duckdb/issues/25113), [duckdb/duckdb#27619](https://github.com/duckdb/duckdb/pull/27619) | 2.0.1 (unreleased; in the 2.0.1 and 2.1.0 nightlies) | sverify raises "non-ASCII text differs between engines" for these on non-ASCII text (#195, `Dialect.ascii_o... |
| [DD-3](bugs/DD-3.json) | DuckDB | filed | [duckdb/duckdb#28329](https://github.com/duckdb/duckdb/issues/28329), [duckdb/duckdb#28344](https://github.com/duckdb/duckdb/pull/28344) |  | The SQL writer returns NaN when an input is NaN (#54, `Dialect.var_nan`, `Dialect.nan_through`) on every di... |
| [DD-4](bugs/DD-4.json) | DuckDB | filed | [duckdb/duckdb#25521](https://github.com/duckdb/duckdb/issues/25521), [duckdb/duckdb#27969](https://github.com/duckdb/duckdb/pull/27969) |  | A `Scan` reads each double column through `CASE WHEN isnan(x) THEN 'NaN' ELSE x + 0.0 END`, which DuckDB ke... |
| [DD-5](bugs/DD-5.json) | DuckDB | filed | [duckdb/duckdb-python#568](https://github.com/duckdb/duckdb-python/issues/568) |  | sverify has no 128-bit integers. |
| [DD-7](bugs/DD-7.json) | DuckDB | fixed upstream | [duckdb/duckdb#27300](https://github.com/duckdb/duckdb/pull/27300), [duckdb/duckdb#27619](https://github.com/duckdb/duckdb/pull/27619) | 2.0.1 | No workaround yet: |
| [PL-7](bugs/PL-7.json) | Polars | fixed upstream | [pola-rs/polars#22284](https://github.com/pola-rs/polars/issues/22284), [pola-rs/polars#28521](https://github.com/pola-rs/polars/issues/28521) | 2.2.0 | sverify collects every translated plan with `predicate_pushdown=False` (`sverify_polars.engine`), so its pl... |
| [SP-1](bugs/SP-1.json) | Spark | filed | https://issues.apache.org/jira/browse/SPARK-45438 |  | The Spark profile (#739) writes `negate` of a `DECIMAL(p,s)` as `-x` up to 34 digits and as `0 - x` past th... |
| [SP-2](bugs/SP-2.json) | Spark | filed | https://issues.apache.org/jira/browse/SPARK-59859 |  | The reference raises outside 0001-01-01 … 9999-12-31 (`date_range`, #251), so the Spark profile needs a ran... |
| [SG-1](bugs/SG-1.json) | SQLGlot | fixed upstream | [tobymao/sqlglot#8887](https://github.com/tobymao/sqlglot/issues/8887), [tobymao/sqlglot#8898](https://github.com/tobymao/sqlglot/pull/8898) | 30.30.0 | The lift refuses such names (#252, b387dcd). |
| [SG-3](bugs/SG-3.json) | SQLGlot | fixed upstream | [tobymao/sqlglot#8541](https://github.com/tobymao/sqlglot/issues/8541), [tobymao/sqlglot#8888](https://github.com/tobymao/sqlglot/issues/8888), [tobymao/sqlglot#8896](https://github.com/tobymao/sqlglot/pull/8896) | 30.30.0 | Obsolete for sverify: |
| [SG-4](bugs/SG-4.json) | SQLGlot | fixed upstream | [tobymao/sqlglot#8889](https://github.com/tobymao/sqlglot/issues/8889), [tobymao/sqlglot#8892](https://github.com/tobymao/sqlglot/pull/8892) | 30.30.0 | The lift refuses a number with an underscore not between two digits (`_check_numbers`). |
| [SG-5](bugs/SG-5.json) | SQLGlot | fixed upstream | [tobymao/sqlglot#8890](https://github.com/tobymao/sqlglot/issues/8890), [tobymao/sqlglot#8893](https://github.com/tobymao/sqlglot/pull/8893) | 30.30.0 | The lift refuses `t.*` with `USING` (`_check_using_stars`). |
| [SG-6](bugs/SG-6.json) | SQLGlot | fixed upstream | [tobymao/sqlglot#8891](https://github.com/tobymao/sqlglot/issues/8891), [tobymao/sqlglot#8897](https://github.com/tobymao/sqlglot/pull/8897) | 30.30.0 | The lift and the replay write it out as `(SELECT * FROM t)` on SQLGlot's own tokens before parsing (`sql_li... |
| [SG-7](bugs/SG-7.json) | SQLGlot | fixed upstream | [ibis-project/ibis#12124](https://github.com/ibis-project/ibis/issues/12124), [ibis-project/ibis#12104](https://github.com/ibis-project/ibis/pull/12104), [ibis-project/ibis#12101](https://github.com/ibis-project/ibis/issues/12101) | the Ibis release after 12.0.0 (unreleased; on main since f73d329) | sverify requires `sqlglot>=30.8.0,<30.18` (#442, #1485). |
| [SG-10](bugs/SG-10.json) | SQLGlot | fixed upstream | [tobymao/sqlglot#8840](https://github.com/tobymao/sqlglot/pull/8840) | 30.30.0 | The SQL lift refuses `~` and `!~` between two operands, from the tokens, before parsing (`_check_regex_oper... |
| [DL-1](bugs/DL-1.json) | delta-rs | filed | [delta-io/delta-rs#4797](https://github.com/delta-io/delta-rs/pull/4797), [delta-io/delta-rs#4978](https://github.com/delta-io/delta-rs/issues/4978), [delta-io/delta-rs#5005](https://github.com/delta-io/delta-rs/pull/5005) |  | Test against moto in another process (`moto_server`). |
| [PI-1](bugs/PI-1.json) | pyiceberg | fixed upstream | [apache/iceberg-python#4401](https://github.com/apache/iceberg-python/pull/4401), [apache/iceberg-python#4396](https://github.com/apache/iceberg-python/issues/4396), [apache/iceberg-python#4130](https://github.com/apache/iceberg-python/issues/4130) | unreleased (main after 0.12.0, apache/iceberg-python#4401) | `IcebergSource` reads file statistics into preconditions (`io/_common.py`, `stats_facts`) and drops a doubl... |
| [DF-1](bugs/DF-1.json) | DataFusion | filed | [apache/datafusion#12956](https://github.com/apache/datafusion/issues/12956), [apache/datafusion#25742](https://github.com/apache/datafusion/pull/25742) |  | Frontend no longer used (#264) |
| [DF-2](bugs/DF-2.json) | DataFusion | fixed upstream | [apache/datafusion#17716](https://github.com/apache/datafusion/issues/17716), [apache/datafusion#18691](https://github.com/apache/datafusion/pull/18691) | 52.0.0 | Frontend no longer used (#264) |
| [DF-3](bugs/DF-3.json) | DataFusion | fixed upstream | [apache/datafusion#22661](https://github.com/apache/datafusion/issues/22661), [apache/datafusion#22664](https://github.com/apache/datafusion/pull/22664), [apache/datafusion#24461](https://github.com/apache/datafusion/issues/24461) | 56.0.0 (unreleased) | Frontend no longer used (#264) |
| [DF-4](bugs/DF-4.json) | DataFusion | filed | [apache/datafusion#27058](https://github.com/apache/datafusion/issues/27058), [apache/datafusion#27073](https://github.com/apache/datafusion/pull/27073) |  | none |
| [DF-6](bugs/DF-6.json) | DataFusion | fixed upstream | [apache/datafusion#23608](https://github.com/apache/datafusion/issues/23608), [apache/datafusion#23672](https://github.com/apache/datafusion/pull/23672) | 55.0.0 | Frontend no longer used (#264) |
| [DF-8](bugs/DF-8.json) | DataFusion | filed | [apache/datafusion#25208](https://github.com/apache/datafusion/issues/25208), [apache/datafusion#17910](https://github.com/apache/datafusion/issues/17910), [apache/datafusion#25527](https://github.com/apache/datafusion/pull/25527), [apache/datafusion#23468](https://github.com/apache/datafusion/pull/23468) |  | Grouping sets come through the SQLGlot lift instead (M2) |
| [DF-9](bugs/DF-9.json) | DataFusion | filed | [apache/datafusion#11545](https://github.com/apache/datafusion/issues/11545) |  | Not needed anymore |
| [DF-10](bugs/DF-10.json) | DataFusion | filed | [apache/datafusion#27059](https://github.com/apache/datafusion/issues/27059), [apache/datafusion#27072](https://github.com/apache/datafusion/pull/27072) |  | None: |
| [DF-11](bugs/DF-11.json) | DataFusion | fixed upstream | [apache/datafusion#22049](https://github.com/apache/datafusion/issues/22049), [apache/datafusion#22051](https://github.com/apache/datafusion/pull/22051) | 54.0.0 | None: |
| [DF-18](bugs/DF-18.json) | DataFusion | fixed upstream | [apache/datafusion#21060](https://github.com/apache/datafusion/issues/21060), [apache/datafusion#21405](https://github.com/apache/datafusion/pull/21405) | 55.0.0 | `translate` is not modelled (`core/Sverify/Core/Text.lean`, #60); |

## By class and project

| Project | report | filed | fixed | duplicate | not-a-bug | spec-gap | unverified | total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| DuckDB | 8 | 3 | 7 | 1 | 2 | 0 | 3 | 24 |
| Polars | 7 | 0 | 2 | 4 | 3 | 0 | 8 | 24 |
| Spark | 8 | 2 | 0 | 0 | 0 | 0 | 1 | 11 |
| SQLGlot | 2 | 0 | 7 | 0 | 1 | 0 | 8 | 18 |
| Ibis | 9 | 0 | 0 | 4 | 0 | 0 | 2 | 15 |
| delta-rs | 2 | 1 | 0 | 1 | 0 | 0 | 1 | 5 |
| pyiceberg | 0 | 0 | 1 | 0 | 0 | 0 | 1 | 2 |
| DataFusion | 5 | 5 | 6 | 3 | 5 | 0 | 1 | 25 |
| Substrait | 3 | 0 | 0 | 1 | 0 | 15 | 0 | 19 |
| total | 44 | 11 | 23 | 14 | 11 | 15 | 25 | 143 |

The classes:

- `report`: reproduces on the latest release or main, and no upstream issue reports it.
- `filed`: reported upstream, still open.
- `fixed`: fixed on the project's main, released or due in a release.
- `duplicate`: an open upstream issue covers it: a comment there with the case.
- `not-a-bug`: documented or intended, or matters only to sverify's model (an engine fact).
- `spec-gap`: Substrait leaves it unspecified: for the spec discussion.
- `unverified`: not yet checked against the latest release.

filed: [DD-3](bugs/DD-3.json), [DD-4](bugs/DD-4.json), [DD-5](bugs/DD-5.json), [SP-1](bugs/SP-1.json), [SP-2](bugs/SP-2.json), [DL-1](bugs/DL-1.json), [DF-1](bugs/DF-1.json), [DF-4](bugs/DF-4.json), [DF-8](bugs/DF-8.json), [DF-9](bugs/DF-9.json), [DF-10](bugs/DF-10.json).

fixed: [DD-1](bugs/DD-1.json), [DD-7](bugs/DD-7.json), [DD-17](bugs/DD-17.json), [DD-18](bugs/DD-18.json), [DD-19](bugs/DD-19.json), [DD-20](bugs/DD-20.json), [DD-21](bugs/DD-21.json), [PL-7](bugs/PL-7.json), [PL-14](bugs/PL-14.json), [SG-1](bugs/SG-1.json), [SG-3](bugs/SG-3.json), [SG-4](bugs/SG-4.json), [SG-5](bugs/SG-5.json), [SG-6](bugs/SG-6.json), [SG-7](bugs/SG-7.json), [SG-10](bugs/SG-10.json), [PI-1](bugs/PI-1.json), [DF-2](bugs/DF-2.json), [DF-3](bugs/DF-3.json), [DF-6](bugs/DF-6.json), [DF-11](bugs/DF-11.json), [DF-18](bugs/DF-18.json), [DF-22](bugs/DF-22.json).

not-a-bug: [DD-2](bugs/DD-2.json), [DD-15](bugs/DD-15.json), [PL-3](bugs/PL-3.json), [PL-4](bugs/PL-4.json), [PL-13](bugs/PL-13.json), [SG-2](bugs/SG-2.json), [DF-5](bugs/DF-5.json), [DF-7](bugs/DF-7.json), [DF-23](bugs/DF-23.json), [DF-24](bugs/DF-24.json), [DF-25](bugs/DF-25.json).

spec-gap: [ST-1](bugs/ST-1.json), [ST-2](bugs/ST-2.json), [ST-3](bugs/ST-3.json), [ST-4](bugs/ST-4.json), [ST-5](bugs/ST-5.json), [ST-6](bugs/ST-6.json), [ST-7](bugs/ST-7.json), [ST-8](bugs/ST-8.json), [ST-9](bugs/ST-9.json), [ST-10](bugs/ST-10.json), [ST-11](bugs/ST-11.json), [ST-12](bugs/ST-12.json), [ST-16](bugs/ST-16.json), [ST-17](bugs/ST-17.json), [ST-18](bugs/ST-18.json).
