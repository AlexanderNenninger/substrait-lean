# Upstream bugs

<style>
main table, main .gd-table-scroll > table {
  table-layout: fixed; width: 100% !important; min-width: 0; font-size: 0.85rem;
}
main table th, main table td {
  overflow-wrap: anywhere; white-space: normal; vertical-align: top;
}
main table code { white-space: normal; }
main :not(pre) > code { font-size: 0.875em !important; line-height: inherit; }
main section.level2 {
  border-top: 1px solid var(--bs-border-color, #dee2e6);
  margin-top: 2.25rem; padding-top: 0.75rem;
}
main .ledger-meta {
  font-style: italic; font-size: 0.9em; color: var(--bs-secondary-color, #6c757d);
}
main .ledger-meta p { margin-bottom: 0.75rem; }
</style>

Bugs and surprising behaviours sverify found in the projects it builds on, from [`upstream/bugs/`](https://github.com/AlexanderNenninger/substrait-lean/tree/main/upstream/bugs) ([the format](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bug.schema.json), [the prefixes](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/README.md)).


# DataFusion


## DF-1: `EXCEPT ALL` is planned as a left anti join, which loses multiplicities


Project: DataFusion 51; status: filed.


`EXCEPT ALL` is planned as a left anti join, which loses multiplicities.

Reproduction:

- `[1,1,2,3] EXCEPT ALL [1,3]` gives `[2]`, not `[1,2]` (DuckDB `setops/test_pg_union.test:339,350`)

How sverify handles it:

- Frontend no longer used (#264)

Status: filed [\#12956](https://github.com/apache/datafusion/issues/12956), open; reproduces on 55.0.0 and main still plans a left anti join; fix PR [\#25742](https://github.com/apache/datafusion/pull/25742) closed unmerged

See: upstream <https://github.com/apache/datafusion/issues/12956>, <https://github.com/apache/datafusion/pull/25742>; pull requests [\#264](https://github.com/AlexanderNenninger/substrait-lean/pull/264).

Found by replay, FACTS S6.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, datafusion core 55.1.0: repro on 51.0.0 and 55.0.0 (latest PyPI); main read at ee55effccc


## DF-2: `FETCH FIRST n ROWS ONLY` is dropped: the plan has no limit


Project: DataFusion 51; status: fixed upstream; fixed in 52.0.0.


`FETCH FIRST n ROWS ONLY` is dropped: the plan has no limit.

Reproduction:

- DuckDB `parser/fetch_first.test`

How sverify handles it:

- Frontend no longer used (#264)

Status: fixed upstream in 52.0.0 ([\#17716](https://github.com/apache/datafusion/issues/17716), PR [\#18691](https://github.com/apache/datafusion/pull/18691)): `FETCH` is now refused

See: upstream <https://github.com/apache/datafusion/issues/17716>, <https://github.com/apache/datafusion/pull/18691>; pull requests [\#264](https://github.com/AlexanderNenninger/substrait-lean/pull/264).

Found by FACTS S6.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, datafusion core 55.1.0: 51.0.0 drops FETCH, 55.0.0 refuses it; 52.0.0 tag contains c89cb70


## DF-3: The Substrait producer drops `DISTINCT` and `FILTER (WHERE …)` of a window aggregate: \`COUNT(DISTINCT s) …


Project: DataFusion 51; status: fixed upstream; fixed in 56.0.0 (unreleased).


The Substrait producer drops `DISTINCT` and `FILTER (WHERE …)` of a window aggregate: `COUNT(DISTINCT s) OVER (…)` counts every row.

Reproduction:

- DuckDB `window/test_window_distinct.test:76`

How sverify handles it:

- Frontend no longer used (#264)

Status: filed [\#22661](https://github.com/apache/datafusion/issues/22661), closed; fixed on main by [\#22664](https://github.com/apache/datafusion/pull/22664), on branch-56 for 56.0.0 (unreleased, [\#24461](https://github.com/apache/datafusion/issues/24461)); reproduces on 55.0.0, the latest release (crates.io 55.2.0).

See: upstream <https://github.com/apache/datafusion/issues/22661>, <https://github.com/apache/datafusion/pull/22664>, <https://github.com/apache/datafusion/issues/24461>; pull requests [\#264](https://github.com/AlexanderNenninger/substrait-lean/pull/264).

Found by FACTS S6.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: reproduces on 51.0.0 and 55.0.0; fix on main and branch-56, no release yet
- Checked 2026-11-07 against datafusion 55.0.0: triage: release and issue state checked


## DF-4: `GROUP BY k, k` writes two grouping expressions, and the projection above reads the aggregate's columns …


Project: DataFusion 51; status: filed.


`GROUP BY k, k` writes two grouping expressions, and the projection above reads the aggregate's columns shifted by one. On main (since \#23468) the key is written once but referenced twice in the grouping, and the round trip is still wrong.

Reproduction:

- DuckDB `aggregate/group/test_group_by.test:149`

Status: filed [\#27058](https://github.com/apache/datafusion/issues/27058), open; fix PR [\#27073](https://github.com/apache/datafusion/pull/27073) open. Reproduces on 55.0.0; on main [\#23468](https://github.com/apache/datafusion/pull/23468) shares the repeated key in `grouping_expressions` but still references it twice, so the round trip stays wrong

See: upstream <https://github.com/apache/datafusion/issues/27058>, <https://github.com/apache/datafusion/pull/27073>.

Found by FACTS S6.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: reproduces on 51.0.0 and 55.0.0; main read at ee55effccc, not run


## DF-5: `SELECT *` of a `NATURAL JOIN` keeps both copies of the join columns


Project: DataFusion 51; status: not a bug.


`SELECT *` of a `NATURAL JOIN` keeps both copies of the join columns.

Reproduction:

- DuckDB `catalog/case_insensitive_using.test:123-138`

How sverify handles it:

- Frontend no longer used (#264)

Status: not a bug: DataFusion keeps quoted identifiers case-sensitive (`enable_ident_normalization`), so `"hello"` and `"HELLO"` share no column

See: pull requests [\#264](https://github.com/AlexanderNenninger/substrait-lean/pull/264).

Found by FACTS S6.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: same on 51.0.0 and 55.0.0


## DF-6: The Substrait producer writes `FROM (VALUES …)` as an empty virtual table: the rows are dropped


Project: DataFusion 51; status: fixed upstream; fixed in 55.0.0.


The Substrait producer writes `FROM (VALUES …)` as an empty virtual table: the rows are dropped.

Reproduction:

- any `SELECT * FROM (VALUES (1), (2))`

How sverify handles it:

- Frontend no longer used (#264)

Status: fixed upstream in 55.0.0 ([\#23608](https://github.com/apache/datafusion/issues/23608), PR [\#23672](https://github.com/apache/datafusion/pull/23672)): the producer writes the rows to `expressions`

See: upstream <https://github.com/apache/datafusion/issues/23608>, <https://github.com/apache/datafusion/pull/23672>; pull requests [\#264](https://github.com/AlexanderNenninger/substrait-lean/pull/264).

Found by FACTS S3.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: 51.0.0 writes no `expressions`, 55.0.0 writes 2 rows


## DF-7: SQL decimal literals beyond double precision are read as doubles: \`100000000000000000000 \> …


Project: DataFusion 51; status: not a bug.


SQL decimal literals beyond double precision are read as doubles: `100000000000000000000 > 99999999999999999999.99999` is false. Possibly intended.

Reproduction:

- DuckDB `cast/decimal_float_cast.test:10`

Status: not a bug: `datafusion.sql_parser.parse_float_as_decimal` defaults to false; [\#14612](https://github.com/apache/datafusion/issues/14612) (open) proposes flipping it

See: upstream <https://github.com/apache/datafusion/issues/14612>.

Found by FACTS S4.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, datafusion core 55.1.0: same on 51.0.0 and 55.0.0


## DF-8: The Substrait producer encodes grouping sets against the spec: the extra column is a bitmask where the …


Project: DataFusion 51; status: filed.


The Substrait producer encodes grouping sets against the spec: the extra column is a bitmask where the spec says the grouping set's index, and the grouping expressions are laid out differently.

Reproduction:

- TPC-DS q27/q36 (#229)

How sverify handles it:

- Grouping sets come through the SQLGlot lift instead (M2)

Status: filed [\#25208](https://github.com/apache/datafusion/issues/25208) (bitmask), open, fix PR [\#25527](https://github.com/apache/datafusion/pull/25527) closed unmerged; the layout ([\#17910](https://github.com/apache/datafusion/issues/17910)) is fixed on main by [\#23468](https://github.com/apache/datafusion/pull/23468), for 56.0.0 (unreleased)

See: issues [\#229](https://github.com/AlexanderNenninger/substrait-lean/issues/229); upstream <https://github.com/apache/datafusion/issues/25208>, <https://github.com/apache/datafusion/issues/17910>, <https://github.com/apache/datafusion/pull/25527>, <https://github.com/apache/datafusion/pull/23468>.

Found by pi3, \#229.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: reproduces on 51.0.0 and 55.0.0 (bitmask and layout)


## DF-9: The Substrait producer registers no proper extension URNs (placeholder references)


Project: DataFusion 51; status: filed.


The Substrait producer registers no proper extension URNs (placeholder references).

Reproduction:

- any plan with a function

How sverify handles it:

- Not needed anymore

Status: filed [\#11545](https://github.com/apache/datafusion/issues/11545), open; reproduces on 55.0.0 and main still writes `u32::MAX` references

See: issues [\#231](https://github.com/AlexanderNenninger/substrait-lean/issues/231); upstream <https://github.com/apache/datafusion/issues/11545>.

Found by \#231 findings.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: reproduces on 51.0.0 and 55.0.0


## DF-10: The Substrait consumer doesn't know Substrait's `shift_left`/`shift_right`


Project: DataFusion 51; status: filed.


The Substrait consumer doesn't know Substrait's `shift_left`/`shift_right`.

Reproduction:

- a plan calling them, run through `from_substrait_plan`

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: filed [\#27059](https://github.com/apache/datafusion/issues/27059), open; consumer fix PR [\#27072](https://github.com/apache/datafusion/pull/27072) open. Reproduces on 55.0.0 and main

See: upstream <https://github.com/apache/datafusion/issues/27059>, <https://github.com/apache/datafusion/pull/27072>; pull requests [\#215](https://github.com/AlexanderNenninger/substrait-lean/pull/215).

Found by \#215.

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, substrait 0.37.1, datafusion core 55.1.0: reproduces on 51.0.0 and 55.0.0; main read at ee55effccc


## DF-11: `NTILE(k)` computes `⌊i · min(k, n) / n⌋ + 1`, which spreads the larger buckets out; the SQL standard (and …


Project: DataFusion 51; status: fixed upstream; fixed in 54.0.0.


`NTILE(k)` computes `⌊i · min(k, n) / n⌋ + 1`, which spreads the larger buckets out; the SQL standard (and DuckDB, Spark, Snowflake, PostgreSQL) puts the `n % k` larger buckets first.

Reproduction:

- `select ntile(4) over (order by i) from (values (0),(1),(2),(3),(4),(5),(6),(7),(8),(9)) t(i)` gives `1 1 1 2 2 3 3 3 4 4`; the standard gives `1 1 1 2 2 2 3 3 4 4` (DataFusion 51.0.0)

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: fixed upstream in 54.0.0 ([\#22049](https://github.com/apache/datafusion/issues/22049), PR [\#22051](https://github.com/apache/datafusion/pull/22051))

See: upstream <https://github.com/apache/datafusion/issues/22049>, <https://github.com/apache/datafusion/pull/22051>.

Found by M2 (ntile).

- Checked 2026-11-03 against datafusion 55.0.0: against the latest releases
- Checked 2026-11-04 against datafusion 55.0.0, datafusion core 55.1.0: 51.0.0 wrong, 55.0.0 right; 54.0.0 tag contains 2bf1db5


## DF-12: The Substrait consumer was said to lose table qualifiers at a `UNION ALL`, so the duplicate column names …


Project: DataFusion 51; status: unverified; kind: bug.


The Substrait consumer was said to lose table qualifiers at a `UNION ALL`, so the duplicate column names broke a later join.

Reproduction:

- Substrait plans (Lean's `--write`) of `select u.k, u.x, c.z from (select k, x from a union all select k, y from b) u join c on u.k = c.k`, of a union of two joins under a join, and of `(select k from a union all select k from a) u join a on u.k = a.k`, run through `datafusion.substrait.Consumer`: all give the rows DuckDB gives (51.0.0 and 55.0.0).

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Not reproduced on 51.0.0 or 55.0.0: plans with a `UNION ALL` under a join, of joins and of one table with itself, all ran correctly through the Substrait consumer. Recorded because the checker split delta plans into union-free terms for it (`Rel.terms`) until \#1158.

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: consumer repros of three union-under-join plans; none fails
- Checked 2026-11-08 against datafusion 55.0.0: consumer repros of three union-under-join plans; none fails


## DF-13: Doubles compare by `f64::total_cmp`: on 51.0.0 `-0.0 < 0.0` and the two zeros are two groups; on 51.0.0 …


Project: DataFusion 51; status: duplicate; kind: bug.


Doubles compare by `f64::total_cmp`: on 51.0.0 `-0.0 < 0.0` and the two zeros are two groups; on 51.0.0 and 55.0.0 a NaN and a negative NaN (or two NaN payloads) are different values in `DISTINCT`, grouping and joins. The reference has one zero and one NaN (D10).

Reproduction:

- `select (-0.0) = 0.0, (-0.0) < 0.0` gives `false, true` on 51.0.0, `true, false` on 55.0.0.
- `select k, count(*) from (values (0.0), (-0.0)) t(k) group by k` gives two groups on 51.0.0, one on 55.0.0.
- `select count(distinct v) from (values (cast('NaN' as double)), (-cast('NaN' as double))) t(v)` gives `2` on both.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Covered by [apache/datafusion#26138](https://github.com/apache/datafusion/issues/26138) (open, the epic for `-0.0` and NaN keys) and the open PR \#26091 (`-NaN = NaN`). The zero sign is fixed by 55.0.0 (`-0.0 = 0.0` is TRUE and they group together); NaN signs and payloads still count as different values.

See: upstream <https://github.com/apache/datafusion/issues/26138>, <https://github.com/apache/datafusion/pull/26091>.

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repros; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: SQL repros; apache/datafusion searched


## DF-14: Integer `+`, `-`, `*` and `SUM` of `BIGINT` wrap around silently past 64 bits (and `INT` past 32); the …


Project: DataFusion 51; status: duplicate; kind: bug.


Integer `+`, `-`, `*` and `SUM` of `BIGINT` wrap around silently past 64 bits (and `INT` past 32); the reference raises.

Reproduction:

- `select 9223372036854775807 + cast(1 as bigint), cast(2147483647 as int) + cast(1 as int)` gives `-9223372036854775808, -2147483648`.
- `select cast(9223372036854775807 as bigint) * 2` gives `-2`.
- `select sum(v) from (values (9223372036854775807), (1)) t(v)` gives `-9223372036854775808`.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Covered by [apache/datafusion#3520](https://github.com/apache/datafusion/issues/3520) (open, overflow handling for the integer types). Reproduces on 55.0.0.

See: issues [\#24](https://github.com/AlexanderNenninger/substrait-lean/issues/24), [\#202](https://github.com/AlexanderNenninger/substrait-lean/issues/202); upstream <https://github.com/apache/datafusion/issues/3520>.

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repros; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: SQL repros; apache/datafusion searched


## DF-15: Grouped `MIN` and `MAX` of doubles start from `±f64::MAX`: a group of `+inf` values has `MIN` …


Project: DataFusion 51; status: confirmed; kind: bug.


Grouped `MIN` and `MAX` of doubles start from `±f64::MAX`: a group of `+inf` values has `MIN` `1.7976931348623157e308`. Grouped `MAX` of `{NaN, 1.0}` is `1.0`, though ungrouped `MAX` of the same values is NaN under DataFusion's own order.

Reproduction:

- `select k, min(v), max(v) from (values (1, cast('inf' as double)), (1, cast('inf' as double))) t(k, v) group by k` gives `1, 1.7976931348623157e308, inf`.
- `select k, min(v), max(v) from (values (1, cast('NaN' as double)), (1, 1.0)) t(k, v) group by k` gives `1, 1.0, 1.0`; `select min(v), max(v) from (values (cast('NaN' as double)), (1.0)) t(v)` gives `1.0, NaN`.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Reproduces on 55.0.0, the latest release. [apache/datafusion#24432](https://github.com/apache/datafusion/issues/24432) (closed by PR \#24433, 2026-08-20) changed grouped float `MIN`/`MAX`, but 55.0.0 still gives these results; no open issue covers them. Main not checked.

See: issues [\#371](https://github.com/AlexanderNenninger/substrait-lean/issues/371).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repros; apache/datafusion searched (#24432 closed)
- Checked 2026-11-08 against datafusion 55.0.0: SQL repros; apache/datafusion searched (#24432 closed)


## DF-16: `SUM` and `AVG` of doubles over a sliding frame subtract the value that leaves the frame, so once an …


Project: DataFusion 51; status: duplicate; kind: bug.


`SUM` and `AVG` of doubles over a sliding frame subtract the value that leaves the frame, so once an infinity is in the running sum it stays: the frames after it are `inf` (or NaN) though their values are finite.

Reproduction:

- `select v, sum(v) over (order by i rows between 1 preceding and current row) from (values (1, 1e308), (2, 1e308), (3, 1.0), (4, 1.0)) t(i, v)` gives `1e308, inf, inf, inf`; the frames' sums are `1e308, inf, 1e308, 2.0`. `avg` gives `inf` likewise.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Covered by [apache/datafusion#26222](https://github.com/apache/datafusion/issues/26222) (open), with the open PR \#26784. Reproduces on 55.0.0.

See: upstream <https://github.com/apache/datafusion/issues/26222>, <https://github.com/apache/datafusion/pull/26784>.

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repros; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: SQL repros; apache/datafusion searched


## DF-17: [date_trunc](../reference/sql.Dialect.md#sverify.sql.Dialect.date_trunc) to a week, month, quarter or year computes in nanoseconds, so a `Timestamp(Microsecond)` …


Project: DataFusion 51; status: confirmed; kind: bug.


[date_trunc](../reference/sql.Dialect.md#sverify.sql.Dialect.date_trunc) to a week, month, quarter or year computes in nanoseconds, so a `Timestamp(Microsecond)` outside ±2⁶³ ns (before 1677 or after 2262) gives a wrong date on 51.0.0 and an error on 55.0.0, though Arrow represents it. Timestamp literals are cast to nanoseconds and fail there too.

Reproduction:

- `select date_trunc('month', arrow_cast('2300-06-15T00:00:00', 'Timestamp(Microsecond, None)'))` gives `1715-11-01` on 51.0.0 and `Timestamp 10428048000000000 out of range` on 55.0.0; `date_part('year', …)` of it is `2300`.
- `select cast('2300-06-15 00:00:00' as timestamp)` fails: `Overflow converting 2300-06-15 00:00:00 to Nanosecond`.

How sverify handles it:

- The reference does not follow DataFusion: its calendar covers the years 0001 to 9999 on every engine (D32, `core/Sverify/Core/Time.lean`), and DataFusion is no longer an engine (U-2026-11-09-drop-datafusion).

Status: Reproduces on 55.0.0, the latest release, which fails where 51.0.0 gave a wrong date. No open issue: \#25129 and \#25432 (closed) fixed other [date_trunc](../reference/sql.Dialect.md#sverify.sql.Dialect.date_trunc) paths. Main not checked.

See: files [`core/Sverify/Core/Time.lean`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/core/Sverify/Core/Time.lean), [`engines/polars/src/sverify_polars/engine.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/src/sverify_polars/engine.py), [`python/src/sverify/sql/core/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql/core/_base.py).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repros; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: SQL repros; apache/datafusion searched


## DF-18: `translate` maps grapheme clusters, so a combining mark stays with its base character: \`translate('ée', …


Project: DataFusion 51; status: fixed upstream; kind: bug; fixed in 55.0.0.


`translate` maps grapheme clusters, so a combining mark stays with its base character: `translate('ée', 'e', 'x')` is `'éx'`. PostgreSQL and DuckDB map code points.

Reproduction:

- `select translate('ée', 'e', 'x')` gives `'éx'` on 51.0.0 and `'x́x'` on 55.0.0.

How sverify handles it:

- `translate` is not modelled (`core/Sverify/Core/Text.lean`, \#60); modelling it per code point is planned.

Status: Fixed upstream ([apache/datafusion#21060](https://github.com/apache/datafusion/issues/21060), PR [\#21405](https://github.com/apache/datafusion/pull/21405), merged 2026-04-09): `translate` uses code points on 55.0.0.

See: issues [\#60](https://github.com/AlexanderNenninger/substrait-lean/issues/60); upstream <https://github.com/apache/datafusion/issues/21060>, <https://github.com/apache/datafusion/pull/21405>; files [`core/Sverify/Core/Text.lean`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/core/Sverify/Core/Text.lean), [`python/src/sverify/ibis_substrait/strings.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/ibis_substrait/strings.py).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repro; 51.0.0 wrong, 55.0.0 right
- Checked 2026-11-08 against datafusion 55.0.0: SQL repro; 51.0.0 wrong, 55.0.0 right


## DF-19: An inner join whose condition has an `=` between two columns of the same input, next to the real key (\`a.k …


Project: DataFusion 51; status: confirmed; kind: bug.


An inner join whose condition has an `=` between two columns of the same input, next to the real key (`a.k = b.k AND a.k = a.x`), fails in the Substrait consumer: it takes every `=` conjunct for an equi-join key pair without checking which side each column comes from. The SQL runs.

Reproduction:

- The Substrait plan (Lean's `--write`) of `select count(*) from a join b on a.k = b.k and a.k = a.x` fails with `type_coercion caused by Schema error: No field named a.x. Valid fields are b.k, b.y.` (55.0.0; 51.0.0 `FieldNotFound`).

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Reproduces on 55.0.0, the latest release. No upstream issue found (searched the Substrait consumer's join handling). Main not checked. sverify's \#98 has the first report.

See: issues [\#98](https://github.com/AlexanderNenninger/substrait-lean/issues/98).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: consumer repro; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: consumer repro; apache/datafusion searched


## DF-20: The Substrait consumer refuses a `ListElement` direct reference (\`Direct reference with types other than …


Project: DataFusion 51; status: confirmed; kind: bug.


The Substrait consumer refuses a `ListElement` direct reference (`Direct reference with types other than StructField is not supported`), so a plan cannot index a list; and on 51.0.0 `cardinality([])` is NULL, where the reference (and 55.0.0) give 0.

Reproduction:

- The Substrait plan (Lean's `--write`) of `select [k, x][2] from a` fails: `This feature is not implemented: Direct reference with types other than StructField is not supported` (51.0.0 and 55.0.0).
- `select cardinality(make_array())` gives NULL on 51.0.0, `0` on 55.0.0.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Reproduces on 55.0.0, the latest release (`not implemented`). [cardinality](../reference/sql.Dialect.md#sverify.sql.Dialect.cardinality) of an empty list is fixed by 55.0.0 (`0`). No upstream issue found. Main not checked.

See: issues [\#94](https://github.com/AlexanderNenninger/substrait-lean/issues/94).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: consumer and SQL repros; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: consumer and SQL repros; apache/datafusion searched


## DF-21: Substrait's `variance` and `std_dev` aggregates, with the `distribution` option for sample or population, …


Project: DataFusion 51; status: confirmed; kind: bug.


Substrait's `variance` and `std_dev` aggregates, with the `distribution` option for sample or population, are not supported by the Substrait consumer, which knows DataFusion's own `var_pop`, `var_samp`, `stddev_pop` and `stddev_samp`.

Reproduction:

- The Substrait plan (Lean's `--write`) of `select var_pop(v), var_samp(v) from f` fails: `Aggregate function variance is not supported: function anchor = 503` (51.0.0 and 55.0.0).

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Reproduces on 55.0.0, the latest release. No upstream issue found. Main not checked.

See: issues [\#54](https://github.com/AlexanderNenninger/substrait-lean/issues/54).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: consumer repro; apache/datafusion searched
- Checked 2026-11-08 against datafusion 55.0.0: consumer repro; apache/datafusion searched


## DF-22: A `UNION ALL` gives record batches whose schemas differ in nullability (and, for a recursive CTE, in …


Project: DataFusion 51; status: fixed upstream; kind: bug; fixed in 55.0.0.


A `UNION ALL` gives record batches whose schemas differ in nullability (and, for a recursive CTE, in column names), and `DataFrame.to_arrow_table()` fails to concatenate them: `Schema at index 1 was different`.

Reproduction:

- `ctx.sql('select 1 as a union all select null').to_arrow_table()` fails on 51.0.0 (`a: int64 not null vs a: int64`) and works on 55.0.0.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: Fixed upstream: on 55.0.0 `DataFrame.to_arrow_table()` concatenates the batches.

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: datafusion-python repro; 51.0.0 fails, 55.0.0 works
- Checked 2026-11-08 against datafusion 55.0.0: datafusion-python repro; 51.0.0 fails, 55.0.0 works


## DF-23: `substr(s, start, n)` with a negative [start](../reference/types.SourceRefresh.md#sverify.types.SourceRefresh.start) counts from left of the first character, where the reference …


Project: DataFusion 51; status: not a bug; kind: bug.


`substr(s, start, n)` with a negative [start](../reference/types.SourceRefresh.md#sverify.types.SourceRefresh.start) counts from left of the first character, where the reference (and DuckDB) count a negative start from the end.

Reproduction:

- `select substr('hello', -1, 3)` gives `'h'` (51.0.0 and 55.0.0); DuckDB gives `'o'`.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: not a bug: DataFusion's `substr` follows PostgreSQL, where a start below 1 is left of the beginning (Substrait's `negative_start` = `LEFT_OF_BEGINNING`).

See: issues [\#209](https://github.com/AlexanderNenninger/substrait-lean/issues/209).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repro
- Checked 2026-11-08 against datafusion 55.0.0: SQL repro


## DF-24: `AVG` of integers is a double; the reference's `AggFn.iavg` has an integer result


Project: DataFusion 51; status: not a bug; kind: bug.


`AVG` of integers is a double; the reference's `AggFn.iavg` has an integer result.

Reproduction:

- `select arrow_typeof(avg(v)) from (values (1), (2)) t(v)` gives `Float64` (51.0.0 and 55.0.0).

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: not a bug: a typing choice. SQL leaves `AVG`'s result type to the implementation (PostgreSQL gives `numeric`, DuckDB a `DOUBLE`), and DataFusion gives `Float64`.

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repro
- Checked 2026-11-08 against datafusion 55.0.0: SQL repro


## DF-25: `round(x, d)` of a double computes `round(x · 10ᵈ) / 10ᵈ`, which differs from DuckDB's `round` where \`x · …


Project: DataFusion 51; status: not a bug; kind: bug.


`round(x, d)` of a double computes `round(x · 10ᵈ) / 10ᵈ`, which differs from DuckDB's `round` where `x · 10ᵈ` is inexact.

Reproduction:

- `select round(1.005, 2)` gives `1.0` (51.0.0 and 55.0.0); DuckDB gives `1.01`.

How sverify handles it:

- None: sverify no longer runs DataFusion. The entry records the bug.

Status: not a bug: a different rounding rule. DataFusion rounds `x · 10ᵈ` as a double; DuckDB rounds the decimal digits of `x` (#335).

See: issues [\#335](https://github.com/AlexanderNenninger/substrait-lean/issues/335).

Found by audit of DataFusion's limits on the shared path (2026-11-08).

- Checked 2026-11-08 against datafusion 51.0.0: SQL repro
- Checked 2026-11-08 against datafusion 55.0.0: SQL repro


# DuckDB


## DD-1: `levenshtein` counts bytes, not code points, on non-ASCII text, and `reverse` works on grapheme clusters


Project: DuckDB 2.0; status: fixed upstream; fixed in 2.0.1 (unreleased; in the 2.0.1 and 2.1.0 nightlies).


`levenshtein` counts bytes, not code points, on non-ASCII text, and `reverse` works on grapheme clusters. Possibly intended: check the docs before filing.

Reproduction:

- `levenshtein('é', 'e')`

How sverify handles it:

- sverify raises "non-ASCII text differs between engines" for these on non-ASCII text (#195, `Dialect.ascii_only`). The guard stays after the fix: Lean's evaluator follows Rust's strings and does not evaluate these functions on non-ASCII text (`core/Sverify/Core/Text.lean`), so the guard is the reference's limit, not DuckDB's workaround alone.

Status: `levenshtein`: filed [\#25113](https://github.com/duckdb/duckdb/issues/25113), closed 2026-10-28 as fixed on main by [\#27619](https://github.com/duckdb/duckdb/pull/27619) and backported to v2.0-cyanoptera; 2.0.0, the latest release, still counts bytes. `reverse`: not a bug, it reverses grapheme clusters on purpose.

See: upstream <https://github.com/duckdb/duckdb/issues/25113>, <https://github.com/duckdb/duckdb/pull/27619>; pull requests [\#195](https://github.com/AlexanderNenninger/substrait-lean/pull/195).

Found by \#195.

- Checked 2026-11-03 against duckdb 2.0.0: against the latest releases
- Checked 2026-11-04 against duckdb 2.0.0: also nightlies 2.0.1.dev2610291258 and 2.1.0.dev2610310630, which give 1
- Checked 2026-11-04 against duckdb 2.0.0: reverse pass: levenshtein's DP runs over bytes (extension/core_functions/scalar/string/levenshtein.cpp#L15-L60), reverse over grapheme clusters (extension/core_functions/scalar/string/reverse.cpp#L24-L29); the text docs say 'single-character edits'; no upstream test covers either on non-ASCII text
- Checked 2026-11-07 against duckdb 2.0.0: triage: release and issue state checked


## DD-2: [error()](../reference/types.Issue.md#sverify.types.Issue.error) with a message built by `concat` shows a NULL argument as an empty string


Project: DuckDB 2.0; status: not a bug.


[error()](../reference/types.Issue.md#sverify.types.Issue.error) with a message built by `concat` shows a NULL argument as an empty string. That's `concat`'s documented NULL handling.

Reproduction:

- `error(concat('x: ', NULL))`

How sverify handles it:

- Guards keep NULL out of the error branch (#255)

Status: not a bug: the docs say `concat` skips `NULL` inputs; same on 2.0.0 and the 2.0.1/2.1.0 nightlies.

See: facts [duckdb-null-concat](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-null-concat); pull requests [\#255](https://github.com/AlexanderNenninger/substrait-lean/pull/255).

Found by \#255.

- Checked 2026-11-03 against duckdb 2.0.0: against the latest releases
- Checked 2026-11-04 against duckdb 2.0.0: also nightlies 2.0.1.dev2610291258 and 2.1.0.dev2610310630
- Checked 2026-11-04 against duckdb 2.0.0: reverse pass: concat skips NULLs (src/function/scalar/string/concat.cpp#L40-L70), as the docs state (sql/functions/text#concatvalue-); pinned by test/sql/function/string/test_concat.test#L68-L72


## DD-3: `VAR_POP` and `STDDEV_POP` of a single NaN are `0.0`, not NaN; with a second value they are NaN


Project: DuckDB 2.0; status: filed.


`VAR_POP` and `STDDEV_POP` of a single NaN are `0.0`, not NaN; with a second value they are NaN. IEEE and every other engine propagate the NaN.

Reproduction:

- `select var_pop(x) from (values ('nan'::double)) t(x)` gives `0.0`

How sverify handles it:

- The SQL writer returns NaN when an input is NaN (#54, [Dialect.var_nan](../reference/sql.Dialect.md#sverify.sql.Dialect.var_nan), [Dialect.nan_through](../reference/sql.Dialect.md#sverify.sql.Dialect.nan_through)) on every dialect, unless the engine's profile states its `agg.var` `stat_algo` row without the shim: Spark's, whose own `VAR_*` gives NaN (spark-var-pop-one-nan). Polars's run returns NaN the same way (`_polars_shims.nan_through`, polars-var-pop-one-nan).

Status: filed [\#28329](https://github.com/duckdb/duckdb/issues/28329), open (reproduced); fix [\#28344](https://github.com/duckdb/duckdb/pull/28344) open. Reproduces on 2.0.0 and the 2.0.1.dev2610291258 and 2.1.0.dev2610310630 nightlies.

See: issues [\#54](https://github.com/AlexanderNenninger/substrait-lean/issues/54); upstream <https://github.com/duckdb/duckdb/issues/28329>, <https://github.com/duckdb/duckdb/pull/28344>; files [`SubstraitLean/EngineTables.lean`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/SubstraitLean/EngineTables.lean), [`engines/polars/src/sverify_polars/shims.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/src/sverify_polars/shims.py), [`python/src/sverify/sql/core/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql/core/_base.py).

Found by \#54.

- Checked 2026-11-03 against duckdb 2.0.0: against the latest releases
- Checked 2026-11-04 against duckdb 2.0.0: also nightlies 2.0.1.dev2610291258 and 2.1.0.dev2610310630
- Checked 2026-11-04 against duckdb 2.0.0: reverse pass: VarPop/STDDevPop Finalize returns count \> 1 ? dsquared / count : 0, so a single NaN gives 0 (extension/core_functions/include/core_functions/aggregate/algebraic/stddev.hpp#L93-L123); probe select var_pop(x), stddev_pop(x) from (values ('nan'::double)) t(x) gives (0.0, 0.0); the var_pop docs are silent on one value and NaN; no upstream test


## DD-4: `read_parquet` trusts a file's min/max statistics for doubles, which Parquet writers compute without NaN


Project: DuckDB 2.0; status: filed.


`read_parquet` trusts a file's min/max statistics for doubles, which Parquet writers compute without NaN. Comparisons are folded from them and row groups skipped, though DuckDB orders NaN above every double: NaN rows go missing or compare wrongly.

Reproduction:

- A Parquet file of `x = [0.5, NaN]` written by pyarrow 26 (min = max = 0.5): `select x <= 100.0 from read_parquet(f)` is TRUE for the NaN, `... where x > 100.0` counts 0 rows, `select max(x)` gives 0.5.

How sverify handles it:

- A `Scan` reads each double column through `CASE WHEN isnan(x) THEN 'NaN' ELSE x + 0.0 END`, which DuckDB keeps no statistics for (#173). Setting `can_have_nan := true` on `read_parquet` might replace the `isnan` rewrite; that is for the sverify owners to decide.

Status: filed [\#25521](https://github.com/duckdb/duckdb/issues/25521), open (reproduced); reproduces on 2.0.0 and the 2.0.1/2.1.0 nightlies. Main adds an opt-in `parquet_can_have_nan` setting ([\#27969](https://github.com/duckdb/duckdb/pull/27969)); the default still trusts the statistics. The wrong `max(x)` is new since 1.5 (1.4.1 gives NaN). The Parquet docs document the `can_have_nan` option (default `false`), with which the reader accounts for NaN in a column's min/max statistics (https://duckdb.org/docs/2.0/data/parquet/overview#parameters): the wrong results under the default are documented behaviour, and the report should cite the option.

See: issues [\#173](https://github.com/AlexanderNenninger/substrait-lean/issues/173); upstream <https://github.com/duckdb/duckdb/issues/25521>, <https://github.com/duckdb/duckdb/pull/27969>; files [`python/tests/test_io_native.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_io_native.py), [`docs/how-it-works.md`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/docs/how-it-works.md).

Found by \#173.

- Checked 2026-11-03 against duckdb 2.0.0: against the latest releases
- Checked 2026-11-04 against duckdb 2.0.0, pyarrow 26.0.1: also nightlies 2.0.1.dev2610291258 and 2.1.0.dev2610310630
- Checked 2026-11-04 against duckdb 2.0.0: reverse pass: float stats are trusted unless nan_count != 0 or can_have_nan (extension/parquet/parquet_statistics.cpp#L90-L117, \#L518-L527; default false at extension/parquet/include/parquet_reader.hpp#L302). The docs state can_have_nan's default and effect (data/parquet/overview#parameters), so the default path is documented; test/sql/copy/parquet/parquet_nan.test#L14-L37 pins only can_have_nan := true


## DD-5: DuckDB exports `HUGEINT` and `UHUGEINT` to Arrow as `decimal128(38, 0)` without a range check


Project: DuckDB 2.0; status: filed.


DuckDB exports `HUGEINT` and `UHUGEINT` to Arrow as `decimal128(38, 0)` without a range check. A `UHUGEINT` of 2^127 or more arrives as a negative decimal (the maximum as -1), and positive values of 10^38 or more are decimals Arrow's validation rejects (pyarrow 26.0.1 accepts -2^127). Nothing raises.

Reproduction:

- ``` python
  import duckdb
  duckdb.sql("SELECT '340282366920938463463374607431768211455'::UHUGEINT AS u, '170141183460469231731687303715884105727'::HUGEINT AS h").to_arrow_table().to_pylist()
  ```

- observed: `[{'u': Decimal('-1'), 'h': Decimal('170141183460469231731687303715884105727')}]`, and `validate(full=True)` of `h` raises "Decimal value … does not fit in precision of decimal128(38, 0)".

How sverify handles it:

- sverify has no 128-bit integers. The replay harness (`sverify_dev.slt`) mirrors a `HUGEINT` or `UHUGEINT` column through Arrow only when all its values are below 10^38 in magnitude, which export exactly, and refuses the table otherwise, or when the column is nested (#618)

Status: known upstream: [duckdb-python#568](https://github.com/duckdb/duckdb-python/issues/568) (UHUGEINT \>= 2^127 negative), open, untriaged; the lossy decimal mapping is deliberate ([duckdb-python#104](https://github.com/duckdb/duckdb-python/issues/104)). The HUGEINT \>= 10^38 half has no issue. Reproduces on 2.0.0 and the 2.0.1/2.1.0 nightlies; `arrow_converter.cpp` unchanged on main (02aa9fa).

See: issues [\#618](https://github.com/AlexanderNenninger/substrait-lean/issues/618); upstream <https://github.com/duckdb/duckdb-python/issues/568>; files [`python/tools/sverify_dev/slt.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/slt.py), [`python/tests/test_slt.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_slt.py).

Found by the characterization pipeline's round 3 (DuckDB's `uhugeint_try_cast.test` L115 replayed through `sverify_dev.slt`).

- Checked 2026-11-04 against duckdb 2.0.0: Python client 2.0.0, pyarrow from the repository's lock
- Checked 2026-11-04 against duckdb 2.0.0, pyarrow 26.0.1: also nightlies 2.0.1.dev2610291258 and 2.1.0.dev2610310630


## DD-6: [least](../reference/sql.Dialect.md#sverify.sql.Dialect.least) and [greatest](../reference/sql.Dialect.md#sverify.sql.Dialect.greatest) on `FLOAT` return a value that is none of their arguments when the winner is `-0.0` …


Project: DuckDB 2.0.0; status: confirmed.


[least](../reference/sql.Dialect.md#sverify.sql.Dialect.least) and [greatest](../reference/sql.Dialect.md#sverify.sql.Dialect.greatest) on `FLOAT` return a value that is none of their arguments when the winner is `-0.0` or a negative NaN: they compare sort keys and decode the winner from its key, which encodes both zeros alike and every NaN as the positive quiet NaN. So `least(-0.0::FLOAT, -0.0::FLOAT)` is `+0.0`. On `DOUBLE` they keep the argument (`least(-0.0, -0.0)` is `-0.0`, `least(-0.0, 0.0)` is `-0.0`), so the two widths disagree.

Reproduction:

- `SELECT signbit(least(-0.0::FLOAT, -0.0::FLOAT)), signbit(least(-0.0::DOUBLE, -0.0::DOUBLE))` gives `false, true`.
- `SELECT signbit(-'nan'::FLOAT), signbit(least(-'nan'::FLOAT, -'nan'::FLOAT)), signbit(least(-'nan'::DOUBLE, -'nan'::DOUBLE))` gives `true, false, true`.
- The same from table columns: `CREATE TABLE t AS SELECT -0.0::FLOAT f, -0.0::FLOAT g, -0.0::DOUBLE d, -0.0::DOUBLE e; SELECT signbit(least(f, g)), signbit(least(d, e)) FROM t` gives `false, true`. (`least(f, f)` is simplified to `f` and keeps the sign.)

How sverify handles it:

- No effect on sverify's results: the reference has one zero and one NaN, and sverify's SQL normalises `-0.0` to `0.0` (duckdb-R14, duckdb-float-signs).

Status: Reproduces on 2.0.0, the latest release; on main (d4eea3f208, 2026-11-06) `least.cpp` still sends `FLOAT` through the sort-key path, read in the source. No upstream issue: duckdb#14239 (closed) is about NULL and NaN order, not the sign.

See: facts [duckdb-float-signs](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-float-signs); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`python/tools/sverify_dev/probe.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/probe.py), [`engines/duckdb/replay/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/duckdb/replay/probes.json).

Found by characterization pipeline round 4 probe (#444), from round 2's source reading.

- Checked 2026-11-04 against duckdb 2.0.0: probe on the pinned release; main not checked
- Checked 2026-11-04 against duckdb nightly: upstream-verify session: reproduces on both nightly builds
- Checked 2026-11-04 against duckdb 2.0.0: reverse pass: FLOAT least/greatest go through SortKeyLeastGreatest (extension/core_functions/scalar/generic/least.cpp#L81-L110, \#L267-L296); the numeric docs are silent on signed zero and NaN; test_least_greatest.test has no -0.0 or NaN case
- Checked 2026-11-07 against duckdb 2.0.0, duckdb main d4eea3f208: triage: repro run on 2.0.0; main read; duckdb/duckdb searched


## DD-7: A `CASE` whose later `WHEN` is a constant expression that raises fails while planning, even when no row …


Project: DuckDB 2.0.0; status: fixed upstream; fixed in 2.0.1.


A `CASE` whose later `WHEN` is a constant expression that raises fails while planning, even when no row reaches that `WHEN`: on a table where every row takes the first branch, and on an empty table. The optimizer's `CASE` simplification evaluates every foldable `WHEN` with `ExpressionExecutor::EvaluateScalar`, which throws, where constant folding uses `TryEvaluateScalar` and leaves a failing expression to run time.

At run time `CASE` is lazy (a raising `ELSE` on rows that never reach it does not raise), so the plan-time fold is the one place where a `CASE` branch is evaluated eagerly.

Reproduction:

- `CREATE TABLE t AS SELECT 1 x; SELECT CASE WHEN x > 0 THEN 1 WHEN 1 // 0 = 1 THEN 2 END FROM t;` raises `Invalid Input Error: Division by zero in expression (1 // 0)`. The same over `CREATE TABLE t (x INTEGER)` (no rows), and `EXPLAIN` of it, raise too; `WHEN 'a'::INTEGER = 1` raises `Conversion Error: Could not convert string 'a' to INT32`.
- For contrast, `SELECT CASE WHEN x > 0 THEN 1 ELSE 1 // 0 END FROM t` returns 1.

How sverify handles it:

- No workaround yet: duckdb-exec-short-circuit records it for the evaluation-order analysis (#604). The fix upstream would be `TryEvaluateScalar` in `CaseSimplificationRule::Apply`, keeping the `WHEN` when folding fails (https://github.com/duckdb/duckdb/blob/v2.0.0/src/optimizer/rule/case_simplification.cpp#L15-L46).
- Since D21 (docs/core-semantics.md, \#609) the reference itself raises on a constant subexpression that raises, in any CASE branch and on an empty table too (`Rel.constIssues`), so DuckDB's plan-time fold (DD-7) no longer breaks a verified plan's no-error guarantee: such a plan is not verified error-free.

Status: Fixed on main by [\#27300](https://github.com/duckdb/duckdb/pull/27300) and [\#27619](https://github.com/duckdb/duckdb/pull/27619) (the `CASE` simplification uses `TryEvaluateScalar`), backported to v2.0-cyanoptera; released in 2.0.1, and 2.0.0 still raises.

See: facts [duckdb-exec-short-circuit](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-exec-short-circuit); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444), [\#604](https://github.com/AlexanderNenninger/substrait-lean/issues/604); upstream <https://github.com/duckdb/duckdb/pull/27300>, <https://github.com/duckdb/duckdb/pull/27619>; files [`python/tools/sverify_dev/probe.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/probe.py), [`engines/duckdb/replay/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/duckdb/replay/probes.json).

Found by characterization pipeline round 4 probe (#444), from round 2's source reading.

- Checked 2026-11-04 against duckdb 2.0.0: probe on the pinned release; main not checked
- Checked 2026-11-04 against duckdb nightly: upstream-verify session: fixed in the nightly builds; no release has the fix yet
- Checked 2026-11-04 against duckdb 2.0.0: reverse pass: case_simplification.cpp#L15-L46 evaluates a foldable WHEN with EvaluateScalar; the CASE docs (https://duckdb.org/docs/2.0/sql/expressions/case) are silent; no upstream test has a raising constant WHEN (test/optimizer/case_simplification.test#L1-L34)
- Checked 2026-11-07 against duckdb 2.0.0: triage: repro run on 2.0.0
- Checked 2026-11-20 against duckdb 2.0.1: released: the repro no longer raises; the CASE is lazy (#2045)


## DD-8: The documentation, not the engine: the numeric functions page …


Project: DuckDB 2.0.0; status: confirmed; kind: bug.


The documentation, not the engine: the numeric functions page (https://duckdb.org/docs/2.0/sql/functions/numeric.html, "Division and Modulo Operators") says "Integer division (`//`), modulo (`%`), and `INTERVAL / 0` throw an `Invalid Input Error` on division by zero instead of returning `NULL`." For FLOAT and DOUBLE, `%` by zero is NaN under the default `ieee_floating_point_ops`: `%` of floats binds `BindBinaryFloatingPoint<ModuloOperator>` (https://github.com/duckdb/duckdb/blob/v2.0.0/src/function/scalar/operator/arithmetic.cpp#L1452-L1469), which runs `std::fmod` without a zero check.

On the same page, the function `fmod` is documented as floored (true: `fmod(-7.5, 2)` is 0.5), while `%` on doubles is C's truncating `fmod` (`-7.5::DOUBLE % 2` is -1.5), and the page never says so: the C name and the operator behave oppositely without a word.

Suggested fix: "modulo (`%`) of integers and decimals", and a sentence that `%` on FLOAT and DOUBLE truncates (C's `fmod`) while the function `fmod` floors.

Reproduction:

- `SELECT 1.0::DOUBLE % 0, 0.0::DOUBLE % 0, 1.0::FLOAT % 0` gives `nan, nan, nan`; `SELECT 1::INTEGER % 0` raises `Invalid Input Error`.
- `SELECT -7.5::DOUBLE % 2, fmod(-7.5, 2)` gives `-1.5, 0.5`.

How sverify handles it:

- No effect on sverify's results: its DuckDB SQL guards a zero divisor of `%` on doubles and writes NaN and ±inf out (duckdb-R15-double-modulus).

Status: A bug in the documentation. Reproduces on 2.0.0; the sentence is unchanged in duckdb-web's `docs/2.0/sql/functions/numeric.md` on main (cab31bd0, 2026-11-07). No issue in duckdb/duckdb-web.

See: facts [duckdb-R15-double-modulus](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-R15-double-modulus); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444).

Found by characterization pipeline reverse pass (#444): the docs read against duckdb-R15-double-modulus.

- Checked 2026-11-04 against duckdb 2.0.0: probe on the pinned release and the 2.0 docs; main and the nightly docs not checked
- Checked 2026-11-07 against duckdb 2.0.0, duckdb-web main cab31bd0: triage: repro run on 2.0.0; docs source read on main


## DD-9: The documentation, not the engine: the numeric functions page …


Project: DuckDB 2.0.0; status: confirmed; kind: bug.


The documentation, not the engine: the numeric functions page (https://duckdb.org/docs/2.0/sql/functions/numeric.html, the operator table and the `pow`/`power` entries) shows `3 ** 4` → `81`, `3 ^ 4` → `81`, `pow(2, 3)` → `8` and `power(2, 3)` → `8`, and never states the result type. The result is always DOUBLE: the function has one signature, `(DOUBLE, DOUBLE) -> DOUBLE` (https://github.com/duckdb/duckdb/blob/v2.0.0/extension/core_functions/scalar/math/numeric.cpp#L1402-L1408). The same page prints DOUBLE results as `1.0` (`fmod(5, 2)`), so the integer-looking examples suggest an integer power.

Suggested fix: show `81.0` and `8.0`, and say the result is DOUBLE: integer arguments convert, so a BIGINT above 2^53 loses digits and nothing checks integer overflow.

Reproduction:

- `SELECT 3 ** 4, typeof(3 ** 4), pow(2, 3), typeof(pow(2, 3))` gives `81.0, DOUBLE, 8.0, DOUBLE`.

How sverify handles it:

- No effect on sverify's results: its DuckDB SQL never calls `POWER` for an integer power and writes it out as checked BIGINT multiplication (duckdb-int-pow).

Status: A minor bug in the documentation. Reproduces on 2.0.0; the examples are unchanged in duckdb-web's `docs/2.0/sql/functions/numeric.md` on main (cab31bd0, 2026-11-07). No issue in duckdb/duckdb-web.

See: facts [duckdb-int-pow](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-int-pow); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`engines/duckdb/src/sverify_duckdb/dialect.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/duckdb/src/sverify_duckdb/dialect.py).

Found by characterization pipeline reverse pass (#444): the docs read against duckdb-int-pow.

- Checked 2026-11-04 against duckdb 2.0.0: probe on the pinned release and the 2.0 docs; main and the nightly docs not checked
- Checked 2026-11-07 against duckdb 2.0.0, duckdb-web main cab31bd0: triage: repro run on 2.0.0; docs source read on main


## DD-10: `CastBigintToFloating` …


Project: DuckDB 2.0.0; status: unverified; kind: bug.


`CastBigintToFloating` (https://github.com/duckdb/duckdb/blob/v2.0.0/src/common/types/hugeint.cpp#L458-L469) computes a negative value as `-REAL_T(UINT64_MAX - lower) - 1`, which rounds twice in `REAL_T`, so the result can be one unit in the last place from the correctly rounded one. `BIGINT` to `DOUBLE` of the same value is correct.

It reaches `avg` of integers: the sum is a `HUGEINT`, and every path that casts it to `DOUBLE` inherits the error for a negative sum of magnitude 2^53 and above.

Reproduction:

- `SELECT (-9007199254740994)::HUGEINT::DOUBLE, (-9007199254740994)::BIGINT::DOUBLE` gives `-9007199254740992.0` and `-9007199254740994.0`. The mean of one value shows it: `SELECT avg(v) FROM (SELECT -9007199254740994::BIGINT v)` gives `-9007199254740992.0`, grouped and ungrouped, where the value is a double.

How sverify handles it:

- None needed in the SQL sverify writes (it casts the sum to `BIGINT` first, `dialect.py`, [int_avg](../reference/sql.Dialect.md#sverify.sql.Dialect.int_avg)). The DuckDB profile's model of `avg` allows for it through the fact's bound (12d-2).

Status: Reproduces on 2.0.0 (Python wheel) on arm64 macOS; read in the source at v2.0.0. Not checked against the latest release or main, and the duckdb/duckdb issues were not searched.

See: facts [duckdb-avg-int](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-avg-int); issues [\#1608](https://github.com/AlexanderNenninger/substrait-lean/issues/1608); files [`engines/duckdb/probes/avg_int_shapes.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/duckdb/probes/avg_int_shapes.py).

Found by worker 8 (#1608 item 12, 12d), ruling 74; engines/duckdb/probes/avg_int_shapes.py, 'negative sum' pool.

- Checked 2026-11-18 against duckdb 2.0.0: probe on arm64 macOS and x86-64 Linux; the source read at v2.0.0


## DD-11: An ungrouped `avg` of integers is rewritten to `SUM / COUNT` in doubles (`AvgRewriteRule`, …


Project: DuckDB 2.0.0; status: unverified; kind: bug.


An ungrouped `avg` of integers is rewritten to `SUM / COUNT` in doubles (`AvgRewriteRule`, https://github.com/duckdb/duckdb/blob/v2.0.0/src/optimizer/aggregate_function_rewriter.cpp#L70-L172), while a grouped or window `avg` keeps the native finalize, `long double(sum) / long double(count)` (https://github.com/duckdb/duckdb/blob/v2.0.0/extension/core_functions/aggregate/algebraic/avg.cpp#L110-L124), which is 80-bit on x86-64 Linux. The two can differ in the last bit: a sibling `SUM` in the select list, or turning the optimizer off, changes the answer.

On the 300 grouped pairs tried with a sum below 2^53 over 1,025 to 19,999 rows where the readings differ, the native path returned the 80-bit value in all 300; the ungrouped query returned the other one.

Reproduction:

- On x86-64 Linux, `CREATE TABLE t AS SELECT 4299183::BIGINT v FROM range(88084) UNION ALL SELECT 4315898::BIGINT;` then compare `SELECT avg(v) FROM t` with `SELECT g, avg(v) FROM (SELECT 0 g, v FROM t) GROUP BY g`; engines/duckdb/probes/avg_int_shapes.py runs 300 such pairs per shape. Sum 378693551270 over 88085 rows is one pair that separates them. Run as written on x86-64 Linux (homelab, 2.0.0): the ungrouped mean is `0x1.0666bcc2506abp+22`, the grouped one `0x1.0666bcc2506acp+22`.

How sverify handles it:

- The fact duckdb-avg-int states the set of values the mean can take over every shape; the profile follows it (12d-2). Nothing is written around it.

Status: Reproduces on 2.0.0 (Python wheel) on x86-64 Linux; arm64 macOS gives the same value for both queries, where `long double` is a double. Not checked against the latest release or main, and the duckdb/duckdb issues were not searched.

See: facts [duckdb-avg-int](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-avg-int); issues [\#1608](https://github.com/AlexanderNenninger/substrait-lean/issues/1608); files [`engines/duckdb/probes/avg_int_shapes.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/duckdb/probes/avg_int_shapes.py).

Found by worker 8 (#1608 item 12, 12d), ruling 74; engines/duckdb/probes/avg_int_shapes.py.

- Checked 2026-11-18 against duckdb 2.0.0: probe on x86-64 Linux (homelab) and arm64 macOS; the source read at v2.0.0; the repro's table run as written on x86-64 Linux


## DD-12: `iceberg_scan` on the metadata of an Iceberg table that was overwritten with no rows raises \`Invalid Input …


Project: DuckDB 2.0.1; status: confirmed; kind: bug.


`iceberg_scan` on the metadata of an Iceberg table that was overwritten with no rows raises `Invalid Input Error: Invalid Avro file block count or size`. The table's snapshot has a manifest list with no entries, which is valid Avro (fastavro reads it as an empty list) and which pyiceberg scans as 0 rows. DuckDB's reader takes the file with no data blocks as corrupt.

A table emptied by a delete that leaves a position-delete file reads as an empty result; the failure needs a snapshot with no manifests at all.

Reproduction:

- `t = catalog.create_table('db.t', schema=pa.schema([('id', pa.int64())])); t.append(pa.table({'id': [1]})); t.overwrite(pa.table({'id': pa.array([], pa.int64())}))`, then `INSTALL iceberg; LOAD iceberg; SELECT * FROM iceberg_scan('<t.metadata_location>')` (pyiceberg 0.10 with a SQLite catalog, DuckDB 2.0.1): the error. The same call before the overwrite returns `(1,)`.

How sverify handles it:

- None in sverify: it reads Iceberg with pyiceberg. The test of the quarantine table's readers (`python/tests/test_io_sink_readers.py`) reads an emptied quarantine table with pyiceberg only and says why.

Status: Reproduces on 2.0.0 and 2.0.1 (the pinned release) with the `iceberg` extension from DuckDB's repository. No issue in duckdb/duckdb or duckdb/duckdb-iceberg names it (searched 2026-11-22). The extension's own version was not checked against its main.

See: files [`python/tests/test_io_sink_readers.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_io_sink_readers.py).

Found by \#2423: DuckDB's iceberg_scan as an outside reader of the quarantine table.

- Checked 2026-11-22 against duckdb 2.0.1: repro run on the pinned release, with fastavro reading the manifest list; the extension's main not checked


# Ibis


## IB-1: Ibis reads the deprecated `pd.options.future.infer_string` in `PandasType.from_ibis` …


Project: Ibis 12.0.0; status: confirmed.


Ibis reads the deprecated `pd.options.future.infer_string` in `PandasType.from_ibis` (`ibis/formats/pandas.py:60`), so every `execute()` warns `Pandas4Warning: The 'future.infer_string' option is deprecated` under pandas 3.1, also for a scalar with no string in it.

Reproduction:

- `python -W error::DeprecationWarning -c "import ibis; ibis.literal(1).execute()"` raises `Pandas4Warning`.

How sverify handles it:

- The checks on data fetch their counts through Arrow (`_count` in `conditions.py`: `to_pyarrow().as_py()`), so users see no warning ([\#479](https://github.com/AlexanderNenninger/substrait-lean/issues/479)). The tests still ignore the message (`filterwarnings` in `python/pyproject.toml`).

Status: Reproduces on 12.0.0 with pandas 3.1.1; Ibis main (6d40f963, 2026-11-05) still reads the option in `ibis/formats/pandas.py` (lines 38 and 60). No upstream issue found.

See: issues [\#479](https://github.com/AlexanderNenninger/substrait-lean/issues/479); files [`python/src/sverify/conditions.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/conditions.py), [`python/pyproject.toml`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/pyproject.toml).

Found by \#479.

- Checked 2026-11-04 against ibis-framework 12.0.0, pandas 3.1.0: confirmed in 429157a (#479)
- Checked 2026-11-04 against ibis-framework 12.0.0, ibis main main f73d329, pandas 3.1.1, duckdb 1.5.6: also pandas 3.1.0
- Checked 2026-11-07 against ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0, pandas 3.1.1: triage: repro run on 12.0.0; main read; ibis-project/ibis searched


## IB-2: Ibis's DuckDB SQL for `TimeTruncate` is `DATE_TRUNC('HOUR', t)` of a TIME, which DuckDB has no overload …


Project: Ibis 12.0.0; status: confirmed.


Ibis's DuckDB SQL for `TimeTruncate` is `DATE_TRUNC('HOUR', t)` of a TIME, which DuckDB has no overload for, so `t.time().truncate("h")` fails to bind on DuckDB.

Reproduction:

- `ibis.to_sql(t.select(x=t.ts.time().truncate("h")), dialect="duckdb")` gives `DATE_TRUNC('HOUR', CAST("t0"."ts" AS TIME))`; DuckDB 2.0.0 raises `Binder Error: No function matches the given name and argument types 'date_trunc(STRING_LITERAL, TIME)'`.

How sverify handles it:

- sverify's DuckDB SQL truncates a time of day on 1970-01-01 and casts back to TIME (`DuckDBDialect.time_trunc`). The coverage case "time truncate" is compared with Lean and the other engines rather than with Ibis's DuckDB SQL (`NO_DUCKDB_SQL` in `coverage_cases/temporal.py`).

Status: Reproduces on 12.0.0 with DuckDB 2.0.0; on Ibis main (6d40f963) the DuckDB compiler still has no `visit_TimeTruncate`. No upstream issue found.

See: facts [duckdb-time-plus-interval](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-time-plus-interval); issues [\#507](https://github.com/AlexanderNenninger/substrait-lean/issues/507); files [`engines/duckdb/src/sverify_duckdb/dialect.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/duckdb/src/sverify_duckdb/dialect.py), [`python/tools/sverify_dev/coverage_cases/temporal.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/coverage_cases/temporal.py).

Found by \#507.

- Checked 2026-11-04 against ibis-framework 12.0.0, duckdb 2.0.0: confirmed while adding the coverage case (#507)
- Checked 2026-11-04 against ibis-framework 12.0.0, ibis main main f73d329, duckdb 2.0.0: also duckdb 1.5.6
- Checked 2026-11-07 against ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0: triage: repro run on 12.0.0; main read; ibis-project/ibis searched


## IB-3: Ibis's DuckDB SQL for `argmin`/`argmax` is `FIRST(x ORDER BY key)`


Project: Ibis 12.0.0; status: confirmed.


Ibis's DuckDB SQL for `argmin`/`argmax` is `FIRST(x ORDER BY key)`. A NULL `x` at the extreme key is intended (since ibis#10227). In a group whose keys are all NULL, it returns the `x` of a NULL-key row, where Ibis's Postgres SQL filters `key IS NOT NULL` and returns NULL.

Reproduction:

- For `t = ibis.memtable({"x": [1, None], "k": [1, 2]})`, `t.x.argmax(t.k)` on the DuckDB backend gives NULL (`FIRST("x" ORDER BY "k" DESC)`), while DuckDB's `max_by(x, k)` and `arg_max(x, k)` give 1. For `x = [5]` and `k = [NULL]`, `argmin` gives 5 and `arg_min` NULL.

How sverify handles it:

- sverify's producer gives `argmin`/`argmax` DuckDB's `arg_min`/`arg_max` meaning, the rows where neither side is NULL (`aggregates.arg_min_max`, `duckdb-arg-min-nulls`). The coverage case "argmin, argmax" is compared with Lean and the other engines rather than with Ibis's DuckDB SQL (`NO_DUCKDB_SQL` in `coverage_cases/aggregation.py`), and the catalogue's `iot-downsample` differs from Ibis's DuckDB SQL on synthetic data with NULL readings.

Status: Reproduces on 12.0.0 and Ibis main (f73d329), for a group whose keys are all NULL: DuckDB's `FIRST(x ORDER BY k)` gives the `x` of a NULL-key row, Ibis's Postgres SQL gives NULL. A NULL `x` at the extreme key is Ibis's chosen meaning ([\#10227](https://github.com/ibis-project/ibis/pull/10227), [\#10193](https://github.com/ibis-project/ibis/issues/10193)), so only the all-NULL-key group goes in the report.

See: facts [duckdb-arg-min-nulls](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/duckdb-facts.md#duckdb-arg-min-nulls); issues [\#53](https://github.com/AlexanderNenninger/substrait-lean/issues/53); files [`python/src/sverify/ibis_substrait/aggregates.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/ibis_substrait/aggregates.py), [`python/tools/sverify_dev/coverage_cases/aggregation.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/coverage_cases/aggregation.py).

Found by \#53.

- Checked 2026-11-04 against ibis-framework 12.0.0, duckdb 2.0.0: found by the catalogue probe of iot-downsample (#53)
- Checked 2026-11-04 against ibis-framework 12.0.0, ibis main main f73d329, duckdb 2.0.0: also duckdb 1.5.6
- Checked 2026-11-07 against ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0: triage: repro run on 12.0.0; ibis-project/ibis searched


## IB-4: `ibis.window(preceding=10, following=-1)` compiles to `ROWS BETWEEN 10 preceding AND -1 following`


Project: Ibis 12.0.0; status: confirmed.


`ibis.window(preceding=10, following=-1)` compiles to `ROWS BETWEEN 10 preceding AND -1 following`. The SQL standard and DuckDB take only non-negative offsets, so DuckDB refuses the query; the signed offset means `1 PRECEDING`.

Reproduction:

- For `t = ibis.table({'s': 'string', 'm': 'timestamp', 'v': 'int64'}, name='t')`, `ibis.to_sql(t.mutate(a=t.v.mean().over(ibis.window(group_by='s', order_by='m', preceding=10, following=-1))), dialect='duckdb')` writes `ROWS BETWEEN 10 preceding AND -1 following`, and DuckDB raises `Invalid Input Error: Window ROWS FOLLOWING expression cannot be negative`. `preceding=-2` writes `-2 preceding` likewise.

How sverify handles it:

- sverify's Ibis producer reads a negative constant offset as the same number of rows on the other side (`following=-1` is `1 PRECEDING`, `windows._bound`), so the catalogue's `fin-volume-spike` verifies and runs; its `native` status (Ibis's own DuckDB SQL) stays an error.

Status: Reproduces on 12.0.0 with DuckDB 2.0.0 (DuckDB raises once the table has rows); `visit_WindowFunction` on Ibis main (6d40f963) still writes the signed offset. No upstream issue: [\#8694](https://github.com/ibis-project/ibis/issues/8694) (closed 2024) made Ibis keep the sign of a range bound, which is what writes `-1 following`.

See: upstream <https://github.com/ibis-project/ibis/issues/8694>; files [`python/src/sverify/ibis_substrait/windows.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/ibis_substrait/windows.py), [`python/tests/test_windows.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_windows.py).

Found by catalogue probe of fin-volume-spike.

- Checked 2026-11-05 against ibis-framework 12.0.0, duckdb 2.0.0: ibis.to_sql and DuckDB's error, from the catalogue probe
- Checked 2026-11-07 against ibis-framework 12.0.0, ibis main 6d40f963, duckdb 2.0.0: triage: repro run on 12.0.0; main read; ibis-project/ibis searched


# Polars


## PL-1: `%` on floats computes `x - y * floor(x / y)`, so a finite `x % inf` is NaN (`inf * 0`), where Python's …


Project: Polars 2.1.0; status: duplicate; kind: bug.


`%` on floats computes `x - y * floor(x / y)`, so a finite `x % inf` is NaN (`inf * 0`), where Python's `%`, which Polars's `%` follows on integers, gives `x` for positive `x` and `inf` for negative `x`. `x % -inf` and `0.0 % inf` are NaN as well.

Reproduction:

- import polars as pl pl.DataFrame({"a": \[5.0, -5.0, 0.0\], "b": \[float("inf")\] \* 3}).select(pl.col("a") % pl.col("b")).to_series().to_list() \# \[nan, nan, nan\]; Python: \[5.0 % inf, -5.0 % inf, 0.0 % inf\] == \[5.0, inf, 0.0\]

How sverify handles it:

- No Polars profile yet; the characterization records it (polars-double-modulus). A writer for the reference's `fmod` would not use `%` for doubles.

Status: Covered by [pola-rs/polars#30398](https://github.com/pola-rs/polars/issues/30398) (open): the same kernel, `l - r * floor(l / r)`, loses `1e20 % 3.0`, and the exact-`fmod` fix proposed there also gives Python's result for `x % inf`. Worth a comment there with this case. Reproduces on Polars 2.1.0.

See: facts [polars-double-modulus](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-double-modulus); upstream <https://github.com/pola-rs/polars/issues/30398>; files [`engines/polars/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/probes/probes.json).

Found by the Polars characterization (sverify_dev.probe_polars, `Float64 % Float64`).

- Checked 2026-11-04 against polars 2.1.0: crates/polars-compute/src/arithmetic/float.rs at py-2.1.0, prim_wrapping_mod
- Checked 2026-11-04 against polars 2.1.0, polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: repros/PL-1.py on 2.1.0 (macOS arm64), in-memory and streaming; main source only: crates/polars-compute/src/arithmetic/float.rs. Duplicate search via gh issue list -state all.
- Checked 2026-11-07 against polars 2.1.0: triage: pola-rs/polars searched; \#30398 open


## PL-2: A `Date` is an `Int32` of days, but chrono's `NaiveDate` covers only about ±262 000 years


Project: Polars 2.1.0; status: duplicate; kind: bug.


A `Date` is an `Int32` of days, but chrono's `NaiveDate` covers only about ±262 000 years. A cast of a larger day count to `Date` succeeds, and then casting it to `String`, printing the frame or reading the value panics (`PanicException: out-of-range date`, from `date32_to_date`'s `expect`) where an error or NULL is expected; `dt.year()` of it is NULL.

Reproduction:

- import polars as pl df = pl.DataFrame({"x": \[2\*\*31 - 1\]}, schema={"x": pl.Int32}).select(pl.col("x").cast(pl.Date)) df.select(pl.col("x").dt.year()).item() \# None df.select(pl.col("x").cast(pl.String)) \# PanicException: out-of-range date

How sverify handles it:

- No Polars profile yet; the characterization records it (polars-date-range). The reference's dates stay within 0001-01-01 … 9999-12-31 (#251), so a guarded plan never builds such a date.

Status: Covered by [pola-rs/polars#25742](https://github.com/pola-rs/polars/issues/25742) (open): printing or casting an out-of-range temporal value panics in `temporal_conversions.rs`; this is the same panic for `Date`. Worth a comment there with this case. Reproduces on Polars 2.1.0.

See: facts [polars-date-range](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-date-range); issues [\#251](https://github.com/AlexanderNenninger/substrait-lean/issues/251); upstream <https://github.com/pola-rs/polars/issues/25742>, <https://github.com/pola-rs/polars/issues/11991>; files [`engines/polars/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/probes/probes.json).

Found by the Polars characterization (sverify_dev.probe_polars, `date-physical-range`).

- Checked 2026-11-04 against polars 2.1.0: crates/polars-arrow/src/temporal_conversions.rs at py-2.1.0, date32_to_date
- Checked 2026-11-04 against polars 2.1.0, polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: repros/PL-2.py on 2.1.0 (macOS arm64), each step in a subprocess, in-memory and streaming; main source only: crates/polars-arrow/src/temporal_conversions.rs date32_to_date.
- Checked 2026-11-07 against polars 2.1.0: triage: pola-rs/polars searched; \#25742 open


## PL-3: When one side of a float `/`, `//` or `%` has length 1 and the other more (a literal divisor on a frame of …


Project: Polars 2.1.0; status: not a bug; kind: bug.


When one side of a float `/`, `//` or `%` has length 1 and the other more (a literal divisor on a frame of two rows or more), Polars computes the reciprocal of the divisor once and multiplies: `x / c` is `x * (1 / c)`, `x // c` is `floor(x * (1 / c))`, `x % c` is `x - c * floor(x * (1 / c))` (`prim_true_div_scalar`, `prim_wrapping_floor_div_scalar`, `prim_wrapping_mod_scalar` in crates/polars-compute/src/arithmetic/float.rs).

So `49.0 / 49.0` is 0.9999999999999999, `49.0 // 49.0` is 0.0 and `49.0 % 49.0` is 49.0, a remainder equal to the divisor. For a subnormal divisor the reciprocal is inf: `0.0 / 1e-310` is NaN and `1e-300 / 1e-310` is inf (IEEE: 0.0 and 10000000000.00003); `%` gives NaN and -inf. `Float32` does the same below about 2.9e-39. On one row, or with two columns, the IEEE kernel runs and gives 1.0, 1.0, 0.0.

Reproduction:

- import polars as pl df = pl.DataFrame({"x": \[49.0, 0.0, 1e-300\]}) df.select(div=pl.col("x") / 49.0, floordiv=pl.col("x") // 49.0, mod=pl.col("x") % 49.0, div_subnormal=pl.col("x") / 1e-310).to_dicts() \# \[{'div': 0.9999999999999999, 'floordiv': 0.0, 'mod': 49.0, 'div_subnormal': inf}, \# {'div': 0.0, 'floordiv': 0.0, 'mod': 0.0, 'div_subnormal': nan}, \# {'div': 2.0408163265306122e-302, 'floordiv': 0.0, 'mod': 1e-300, 'div_subnormal': inf}\] df.head(1).select(div=pl.col("x") / 49.0, floordiv=pl.col("x") // 49.0, mod=pl.col("x") % 49.0).to_dicts() \# \[{'div': 1.0, 'floordiv': 1.0, 'mod': 0.0}\]
- `pl.LazyFrame({"x": [49.0, 0.0, 1e-300] * 2000})` with the same select and `collect(engine="streaming")` gives the same rows as the 3-row frame. The full script is `repros/PL-3.py` in the reports folder.

How sverify handles it:

- sverify does not work around it yet. The Polars profile must widen `fp.div` (`rounding`, `nan_creation`) and `fp.mod` (`division_type`) for a literal divisor, or shim them, for example by dividing two columns.

Status: not a bug upstream: filed [pola-rs/polars#30594](https://github.com/pola-rs/polars/issues/30594), closed as not planned on 2026-11-05 ("Like the linked issues, not a bug"). Polars computes a scalar divisor's reciprocal on purpose; sverify records it in the facts below. The docs that promise IEEE division are PL-8.

See: facts [polars-double-scalar-divisor](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-double-scalar-divisor), [polars-double-divide](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-double-divide), [polars-double-modulus](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-double-modulus), [polars-fp-ieee](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-fp-ieee); upstream <https://github.com/pola-rs/polars/issues/30594>, <https://github.com/pola-rs/polars/issues/23741>, <https://github.com/pola-rs/polars/issues/14596>, <https://github.com/pola-rs/polars/issues/30398>; files [`engines/polars/facts/polars-double-scalar-divisor.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-double-scalar-divisor.json), [`engines/polars/facts/polars-double-divide.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-double-divide.json), [`engines/polars/facts/polars-double-modulus.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-double-modulus.json), [`engines/polars/facts/polars-fp-ieee.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-fp-ieee.json).

Found by characterizing Polars against the formalization (engines/polars/facts, round 2 source reading of the arithmetic kernels, then a manual repro).

- Checked 2026-11-04 against polars 2.1.0: repro in-memory and streaming, macOS arm64; crates/polars-compute/src/arithmetic/float.rs at py-2.1.0
- Checked 2026-11-04 against polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: source only: float.rs's scalar kernels unchanged (last change \#29356, a rename); no build. Duplicate search (gh issue list -search, gh search issues: modulo, reciprocal, subnormal, denormal, floordiv, division nan) found \#23741, \#14596, \#30398, none on subnormal divisors or a remainder equal to the divisor.
- Checked 2026-11-04 against polars 2.1.0, polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: repros/PL-3.py on 2.1.0 (macOS arm64), in-memory and streaming with POLARS_MAX_THREADS=1; main source only: float.rs scalar kernels.
- Checked 2026-11-04 against polars 2.1.0: the report's example with POLARS_VERBOSE=1 and pl.show_versions() on macOS arm64, Python 3.13.14, before filing
- Checked 2026-11-07 against polars 2.1.0: triage: issue state read


## PL-4: `Expr.log()` on `Float32` computes `f32::log(x, base)` with the default base `math.e` cast to `Float32`, …


Project: Polars 2.1.0; status: not a bug; kind: bug.


`Expr.log()` on `Float32` computes `f32::log(x, base)` with the default base `math.e` cast to `Float32`, that is `ln(x) / ln(2.7182817)`, and `ln(2.7182817)` is 0.99999994 in single precision. So the natural logarithm of a `Float32` misses the correctly rounded value by an ulp for many inputs (`log(0.5)` is -0.69314724, numpy's `log` gives -0.6931472). `log10()` is `log(10.0)`, two roundings, also an ulp off (`log10(0.5)`). `Float64` is not affected for the natural log, since `ln(math.e)` rounds to 1.0.

Reproduction:

- import polars as pl s = pl.Series("x", \[0.5, 2.0, 10.0\], dtype=pl.Float32) s.log().to_list() \# \[-0.6931472420692444, 0.6931472420692444, 2.3025853633880615\] s.log10().to_list() \# \[-0.3010299801826477, 0.3010299801826477, 1.0\] \# numpy float32: log \[-0.6931471824645996, 0.6931471824645996, 2.3025851249694824\], log10 \[-0.3010300099849701, 0.3010300099849701, 1.0\]

How sverify handles it:

- sverify does not work around it. `fp32` arithmetic is refused in every profile until \#417's stage 3; a Polars profile that takes `fp32` must widen `fp.log` rounding or shim the natural log.

Status: not a bug by Polars's own terms: the user guide gives no error bound for floating point unless stated ([data types, floating point](https://docs.pola.rs/user-guide/concepts/data-types/overview/#floating-point)), and a maintainer quoted that to close [\#14596](https://github.com/pola-rs/polars/issues/14596). The fact `polars-log-base` records it. A feature request remains possible: `log` with base e, 2 or 10 could call `ln`, `log2` or `log10`. Reproduces on Polars 2.1.0.

See: facts [polars-log-base](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-log-base); issues [\#417](https://github.com/AlexanderNenninger/substrait-lean/issues/417); upstream <https://github.com/pola-rs/polars/issues/23741>; files [`engines/polars/facts/polars-log-base.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-log-base.json).

Found by characterizing Polars against the formalization (engines/polars/facts, round 2 source reading of `LogSeries::log`, then a manual repro).

- Checked 2026-11-04 against polars 2.1.0, numpy 2.5.4: repro on macOS arm64; crates/polars-ops/src/series/ops/log.rs at py-2.1.0
- Checked 2026-11-04 against polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: source only: log.rs and Expr.log unchanged. Duplicate search (float32 log, log precision, natural log float32, log ulp, log base e) found nothing matching.
- Checked 2026-11-04 against polars 2.1.0, numpy 2.5.4, polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: repros/PL-4.py on 2.1.0 (macOS arm64); main source only: crates/polars-ops/src/series/ops/log.rs, py-polars/src/polars/expr/expr.py.
- Checked 2026-11-07 against polars 2.1.0: triage: classified


## PL-5: `pl.cov` and `pl.corr` of `Decimal` columns raise `InvalidOperationError` on the streaming engine and …


Project: Polars 2.1.0; status: confirmed; kind: bug.


`pl.cov` and `pl.corr` of `Decimal` columns raise `InvalidOperationError` on the streaming engine and succeed on the in-memory engine. The streaming reductions (`new_cov_reduction`, `new_pearson_corr_reduction`) require a primitive numeric type, which a decimal is not, while the in-memory path casts decimals to `Float64`. The planner types the result as `Float64` for any numeric input, so the plan resolves and the query fails only at execution.

Reproduction:

- import polars as pl from decimal import Decimal as D lf = pl.LazyFrame( {"a": \[D("1.10"), D("2.20"), D("3.35")\], "b": \[D("1.00"), D("2.00"), D("4.00")\]}, schema={"a": pl.Decimal(10, 2), "b": pl.Decimal(10, 2)}, ) lf.select(pl.cov("a", "b")).collect(engine="in-memory").item() \# 1.6916666666666667 lf.select(pl.corr("a", "b")).collect(engine="in-memory").item() \# 0.9843241382880894 lf.select(pl.cov("a", "b")).collect(engine="streaming") \# InvalidOperationError: `cov` operation not supported for dtype `decimal[10,2]` lf.select(pl.corr("a", "b")).collect(engine="streaming") \# InvalidOperationError: `corr` operation not supported for dtype `decimal[10,2]`

How sverify handles it:

- sverify doesn't work around it yet. The workaround is to cast both inputs to `Float64` before `cov` or `corr`, which is what the in-memory engine does and gives the same result.

Status: Reproduces on Polars 2.1.0, the latest release, with `engine="streaming"`; the dtype checks were unchanged on main on 2026-11-04 (35a2cb73), read in the source. No upstream issue found (searched again 2026-11-07).

See: facts [polars-cov](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-cov), [polars-corr](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-corr); files [`engines/polars/facts/polars-cov.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-cov.json), [`engines/polars/facts/polars-corr.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-corr.json).

Found by the Polars characterization round 2 (source reading of crates/polars-expr/src/reduce/cov.rs, then a manual repro).

- Checked 2026-11-04 against polars 2.1.0: crates/polars-expr/src/reduce/cov.rs at py-2.1.0 (L23-L30, L171-L178: `is_primitive_numeric` checks); crates/polars-expr/src/dispatch/misc.rs L967-L1040 (in memory: other types cast to Float64). Duplicate search: `gh search issues --repo pola-rs/polars` for "cov decimal", "corr decimal", "cov decimal streaming", "cov streaming", "corr streaming", "pearson_corr decimal", "cov operation not supported for dtype decimal" and "operation not supported for dtype decimal" found no matching issue (the last returned other closed Decimal issues: \#26721 product, \#24715 sign, \#29435 floor division).
- Checked 2026-11-04 against polars 2.1.0, polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: repros/PL-5.py on 2.1.0 (macOS arm64), both engines; main source only: crates/polars-expr/src/reduce/cov.rs, reduce/convert.rs.
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


## PL-6: Common-subexpression elimination hoists a fallible expression that two `when/then` branches share (a …


Project: Polars 2.1.0; status: confirmed; kind: bug.


Common-subexpression elimination hoists a fallible expression that two `when/then` branches share (a strict cast) into a `WITH_COLUMNS` evaluated on every row, so the cast raises on the rows the branches' conditions exclude. Without CSE, `when/then` masks the branch and the query succeeds; an eager `DataFrame.select` (no CSE) succeeds too. The same query raises or not depending on an optimization.

Reproduction:

- import polars as pl lf = pl.LazyFrame({"x": \["1", "a"\]}) q = lf.select( pl.when(pl.col("x") == "1").then(pl.col("x").cast(pl.Int64) + 1).alias("a"), pl.when(pl.col("x") == "1").then(pl.col("x").cast(pl.Int64) + 2).alias("b"), ) q.collect() \# InvalidOperationError: conversion from `str` to `i64` failed in column 'x' for 1 out of 2 values: \["a"\] q.collect(engine="streaming") \# the same error q.collect(optimizations=pl.QueryOptFlags(comm_subexpr_elim=False)).rows() \# \[(2, 3), (None, None)\] print(q.explain()) \# SELECT \[when(col("\_\_POLARS_CSER\_…3")).then(col("\_\_POLARS_CSER\_…4") + 1)…\] \# WITH_COLUMNS: \[(col("x") == "1").alias("\_\_POLARS_CSER\_…3"), col("x").strict_cast(Int64).alias("\_\_POLARS_CSER\_…4")\]

How sverify handles it:

- sverify doesn't work around it yet. Its Polars route collects lazily with CSE on, so a plan Lean proves error-free (a CASE guarding a cast, used in two columns) can raise. The workaround is to collect with `optimizations=pl.QueryOptFlags(comm_subexpr_elim=False)`, or to keep fallible expressions out of CSE (Polars could treat strict casts as it does in predicate pushdown's fallible list).

Status: Reproduces on Polars 2.1.0, the latest release, on both engines with CSE on; `csee.rs` was unchanged on main on 2026-11-04 (35a2cb73). No upstream issue found (searched again 2026-11-07).

See: facts [polars-exec-cse-hoist](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-exec-cse-hoist), [polars-exec-when-eager](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-exec-when-eager); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444), [\#604](https://github.com/AlexanderNenninger/substrait-lean/issues/604); files [`engines/polars/facts/polars-exec-cse-hoist.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-exec-cse-hoist.json), [`engines/polars/probes/probes-streaming.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/probes/probes-streaming.json), [`python/tools/sverify_dev/probe_polars.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/probe_polars.py).

Found by the Polars characterization round 4 (streaming probes, `sverify_dev.probe_polars --diff`, construct s-when-cse-lazy), after round 2's source reading of crates/polars-plan/src/plans/optimizer/cse/csee.rs.

- Checked 2026-11-04 against polars 2.1.0: Probe s-when-cse-lazy in engines/polars/probes/probes-streaming.json: raises with CSE on both engines, \[(2, 3), (None, None)\] without. Duplicate search (`gh issue list --repo pola-rs/polars --state all --search`) for "CSE when then", "subexpression when then", "when then otherwise cse", "strict cast when then raise" and "cse error branch": no matching issue (related: \#30252 when/then PanicException, closed; \#20305 CSE in group_by, open).
- Checked 2026-11-04 against polars 2.1.0, polars main 35a2cb73fdf81d89b2117bec152c3530eb3e4146: repros/PL-6.py on 2.1.0 (macOS arm64), both engines, CSE on and off, plus eager; main source only: crates/polars-plan/src/plans/optimizer/cse/csee.rs.
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


## PL-7: Predicate pushdown merges a later filter into an earlier one unless the later predicate is fallible, and …


Project: Polars 2.1.0; status: confirmed; kind: bug.


Predicate pushdown merges a later filter into an earlier one unless the later predicate is fallible, and the fallible list (`is_fallible_top_level`, crates/polars-plan/src/plans/aexpr/mod.rs) holds strict casts, `list.get`/`arr.get` without `null_on_oob`, `replace_strict`, decimal and truncating arithmetic and strict `strptime`. `str.to_integer(strict=True)` raises on text that is not an integer, and it is missing from the list.

So `filter(s != 'x').filter(s.str.to_integer() == 1)` becomes one `FILTER (s != 'x') & (s.str.to_integer() == 1)`. `&` evaluates both sides on every row, so the parse runs on the row the first filter removes and raises. With predicate pushdown off, the query returns the row. Other raising parsers outside the list (`str.to_decimal`, `str.json_decode`, strict temporal parsers other than `strptime`) are the same class; not probed.

Reproduction:

- import polars as pl lf = pl.LazyFrame({"s": \["1", "x"\]}) q = lf.filter(pl.col("s") != "x").filter(pl.col("s").str.to_integer() == 1) q.collect() \# ComputeError: strict integer parsing failed for 1 value(s): \["x"\] q.collect(engine="streaming") \# the same error q.collect(optimizations=pl.QueryOptFlags(predicate_pushdown=False)).rows() \# \[('1',)\] print(q.explain()) \# FILTER (col("s") != "x") & (col("s").str.to_integer(\[dyn int: 10\]) == 1)

How sverify handles it:

- sverify collects every translated plan with `predicate_pushdown=False` (`sverify_polars.engine`), so its plans keep their filter order. The fix upstream is to add `str.to_integer(strict=True)` and the other raising string parsers to `is_fallible_top_level`.

Status: Reproduces on Polars 2.1.0, the latest release; `is_fallible_top_level` was unchanged on main on 2026-11-04 (35a2cb73). No upstream issue: [\#22284](https://github.com/pola-rs/polars/issues/22284) fixed the class for strict casts, and [\#28521](https://github.com/pola-rs/polars/issues/28521) (open) is a strict `strptime` pushed into a Parquet scan.

See: facts [polars-exec-predicate-pushdown](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-exec-predicate-pushdown); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); upstream <https://github.com/pola-rs/polars/issues/22284>, <https://github.com/pola-rs/polars/issues/28521>; files [`engines/polars/src/sverify_polars/engine.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/src/sverify_polars/engine.py), [`engines/polars/facts/polars-exec-predicate-pushdown.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-exec-predicate-pushdown.json).

Found by the Polars characterization reverse pass (2026-11-04): each open fact checked against the source, docstrings and user guide at py-2.1.0 and Polars's own tests, with light probes on both engines; the source reading of predicate pushdown for polars-exec-predicate-pushdown, then a manual repro.

- Checked 2026-11-04 against polars 2.1.0: Repro on both engines, with and without predicate pushdown (Polars 2.1.0, macOS arm64, POLARS_IDEAL_MORSEL_SIZE=64). Source at py-2.1.0: crates/polars-plan/src/plans/aexpr/mod.rs#L294-L355 (the fallible list), crates/polars-plan/src/plans/aexpr/function_expr/strings.rs#L49-L50 and \#L262-L263 (`ToInteger`, a plain elementwise function), crates/polars-plan/src/plans/optimizer/predicate_pushdown/mod.rs#L266-L300 (a filter's predicate is pushed into the filter below). Main at 35a2cb73 (2026-11-04, `gh api repos/pola-rs/polars/contents/crates/polars-plan/src/plans/aexpr/mod.rs?ref=main`): `is_fallible_top_level` at L298-L360 has the same arms, with no `ToInteger`. Duplicate search (`gh issue list --repo pola-rs/polars --state all --search`) for "to_integer predicate pushdown", "str.to_integer filter", "predicate pushdown strict parsing failed", "strict integer parsing failed filter", "fallible predicate pushdown", "is_fallible", "predicate pushdown raises filtered rows", "to_integer strict filter error", "filter pushdown cast error rows removed", "str.to_decimal filter" and "predicate pushdown error string parse": no matching issue. Related: \#22284 (closed: strict casts pushed down, the fix that added the list), \#28521 (open: a fallible `strptime` pushed into `scan_parquet`).
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


## PL-8: The documentation says float division follows IEEE 754, and division by a literal or one-row divisor does not


Project: Polars 2.1.0; status: confirmed; kind: bug.


The documentation says float division follows IEEE 754, and division by a literal or one-row divisor does not. Pages: `Expr.truediv` (https://docs.pola.rs/api/python/stable/reference/expressions/api/polars.Expr.truediv.html, py-polars/src/polars/expr/expr.py#L6928-L6933 at py-2.1.0), Notes: "Zero-division behaviour follows IEEE-754", with 0/0 NaN and n/0 ±infinity; and the user guide (https://docs.pola.rs/user-guide/concepts/data-types-and-structures/#floating-point-numbers, docs/source/user-guide/concepts/data-types-and-structures.md#L176-L190): Polars "generally follows the IEEE 754 floating point standard", with NaN ordering and the sign of zero or NaN as the listed exceptions.

With a length-1 divisor, `/`, `//` and `%` multiply by the reciprocal (crates/polars-compute/src/arithmetic/float.rs#L78-L119, PL-3). A nonzero finite divisor then creates NaN and infinity: `0.0 / 1e-310` is NaN (IEEE 0.0), `1e-300 / 1e-310` is inf (IEEE 1e10), and `49.0 % 49.0` is 49.0, outside `[0, |y|)`. The user guide's accuracy paragraph ("does not provide guarantees on the error") covers the ulp in `49.0 / 49.0 = 0.9999999999999999`; it does not cover a NaN from two finite nonzero operands. Integer `/` casts to `Float64` first, so it takes the reciprocal too.

Secondary: the `floordiv` docstring (expr.py#L6702-L6745) says Polars "first does the floating-point division … and then performs the flooring". With a literal divisor that is `floor(x * (1 / c))`: `pl.col("x") // 49.0` on `x = 49.0` is 0.0 on a frame of two rows or more.

Reproduction:

- import polars as pl pl.DataFrame({"x": \[49.0, 0.0, 1e-300\]}).select( pl.col("x") / 1e-310, (pl.col("x") // 49.0).alias("fd"), (pl.col("x") % 49.0).alias("m") ).to_dict(as_series=False) \# {'x': \[inf, nan, inf\], 'fd': \[0.0, 0.0, 0.0\], 'm': \[49.0, 0.0, 1e-300\]} pl.DataFrame({"a": \[49, 5\]}).select(pl.col("a") / 49, pl.col("a") / 3) \# 49 / 49 = 0.9999999999999999, 5 / 3 = 1.6666666666666665
- On the streaming engine, a frame shorter than the thread count streams as one-row morsels and gives the IEEE values, so which result a row gets depends on the morsel length (polars-double-scalar-divisor).

How sverify handles it:

- Nothing to work around: sverify follows the engine's behaviour, which the facts record. The fix is in Polars's documentation. Suggested fix: list the reciprocal for a scalar divisor among the user guide's exceptions, with the subnormal case, or drop the reciprocal for divisors whose reciprocal overflows.

Status: A bug in the documentation. The engine's behaviour (PL-3) was closed as intended on 2026-11-05 ([\#30594](https://github.com/pola-rs/polars/issues/30594)), so the `truediv` Notes and the user guide's IEEE 754 claim are what is wrong. Unchanged on main (35a2cb73, 2026-11-04). No docs issue found.

See: facts [polars-double-scalar-divisor](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-double-scalar-divisor), [polars-double-divide](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-double-divide), [polars-int-true-divide](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-int-true-divide); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); upstream <https://github.com/pola-rs/polars/issues/23741>, <https://github.com/pola-rs/polars/issues/14596>, <https://github.com/pola-rs/polars/issues/30398>, <https://github.com/pola-rs/polars/issues/30594>; files [`engines/polars/facts/polars-double-scalar-divisor.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-double-scalar-divisor.json), [`engines/polars/facts/polars-double-divide.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-double-divide.json), [`engines/polars/facts/polars-int-true-divide.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-int-true-divide.json).

Found by the Polars characterization reverse pass (2026-11-04): the docstrings and user guide at py-2.1.0 checked against each open fact.

- Checked 2026-11-04 against polars 2.1.0: Repro on Polars 2.1.0 (macOS arm64). Main at 35a2cb73: expr.py#L6931 still reads "Zero-division behaviour follows IEEE-754", the user guide's IEEE paragraph is at data-types-and-structures.md#L178, and `floordiv` still says Polars "first does the floating-point division" (expr.py#L6715). Duplicate search for "truediv reciprocal", "division scalar reciprocal precision", "division by literal not IEEE" and "x / 49.0 0.9999999999999999": no docs issue.
- Checked 2026-11-07 against polars 2.1.0: triage: pola-rs/polars searched; \#30594's state read


## PL-9: The documentation of `Expr.round` …


Project: Polars 2.1.0; status: confirmed; kind: bug.


The documentation of `Expr.round` (https://docs.pola.rs/api/python/stable/reference/expressions/api/polars.Expr.round.html, py-polars/src/polars/expr/expr.py#L2001-L2025 at py-2.1.0) says strategies starting with `half_` "round all values to the *nearest* rounded value, only using the strategy to break ties when a value falls exactly between two rounded values".

`round(d)` rounds `x * 10^d`, itself rounded, and divides back (crates/polars-ops/src/series/ops/round.rs#L100-L136), so a double just below a decimal tie can round up. The double 2.675 is 2.67499999999999982236…, nearer 2.67, and Polars gives 2.68 in both `half_` modes; 1835.665 (1835.66499999999996362…) gives 1835.67 with `half_away_from_zero`. Polars's own `test_round` (py-polars/tests/unit/lazyframe/test_lazyframe.py#L564) expects 1835.67 for the default mode, gets 1835.66, and passes only on its `rel_tol` of 1e-5.

Reproduction:

- import polars as pl pl.Series(\[2.675, 1835.665\]).round(2).to_list() \# \[2.68, 1835.66\] pl.Series(\[2.675, 1835.665\]).round(2, mode="half_away_from_zero").to_list() \# \[2.68, 1835.67\] \# 2.675 is 2.67499999999999982236…, 1835.665 is 1835.66499999999996362…: \# neither is a tie, the nearest values are 2.67 and 1835.66 (Python's round gives both).

How sverify handles it:

- Nothing to work around: sverify follows the engine's behaviour, which the facts record. The fix is in Polars's documentation. Suggested fix: say that a decimal text's ties may round either way (as Python's `round` docs warn), or round the exact value in the kernel.

Status: A bug in the documentation, or in `round`: the docs and the kernel disagree. Reproduces on Polars 2.1.0 (2.675 rounds to 2.68 in both `half_` modes); the docstring was unchanged on main on 2026-11-04. No upstream issue found.

See: facts [polars-round-digits](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-round-digits), [polars-ulp-round](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-ulp-round); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); upstream <https://github.com/pola-rs/polars/issues/12812>; files [`engines/polars/facts/polars-round-digits.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-round-digits.json), [`engines/polars/facts/polars-ulp-round.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-ulp-round.json).

Found by the Polars characterization reverse pass (2026-11-04): the docstrings and user guide at py-2.1.0 checked against each open fact.

- Checked 2026-11-04 against polars 2.1.0: Probe on both engines (POLARS_IDEAL_MORSEL_SIZE=64): `round(2)` of \[2.675, 1835.665, 0.285, 1.005\] is \[2.68, 1835.66, 0.28, 1.0\], with `half_away_from_zero` \[2.68, 1835.67, 0.28, 1.0\]. Main at 35a2cb73: the wording is at expr.py#L2016-L2017. Duplicate search for "round nearest docs 2.675", "round half_to_even 2.675" and "round decimals incorrect": no matching issue.
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


## PL-10: The documentation of `Expr.nan_min` and `Series.nan_min` …


Project: Polars 2.1.0; status: confirmed; kind: bug.


The documentation of `Expr.nan_min` and `Series.nan_min` (https://docs.pola.rs/api/python/stable/reference/expressions/api/polars.Expr.nan_min.html, py-polars/src/polars/expr/expr.py#L3751 and py-polars/src/polars/series/series.py#L2316 at py-2.1.0) says "This differs from numpy's `nanmax` as numpy defaults to propagating NaN values, whereas polars defaults to ignoring them." It should name `nanmin`. In both `nan_max` and `nan_min` the reason describes numpy's `max`/`min`, which propagate NaN, while numpy's `nanmax`/`nanmin` ignore NaN, the opposite of what the sentence attributes to them.

Reproduction:

- Text only. py-polars/src/polars/expr/expr.py at py-2.1.0, `nan_min`: "This differs from numpy's `nanmax` as numpy defaults to propagating NaN values, whereas polars defaults to ignoring them." numpy: `np.nanmin([1.0, np.nan])` is 1.0 and `np.min([1.0, np.nan])` is nan.

How sverify handles it:

- Nothing to work around: sverify follows the engine's behaviour, which the facts record. The fix is in Polars's documentation. Suggested wording: "This matches numpy's `min`, which propagates NaN; Polars's `min` ignores NaN, as numpy's `nanmin` does."

Status: A minor bug in the documentation's text. On main (8dcc6b28, 2026-11-07) `nan_min` names numpy's `nanmin`, so the wrong name is fixed there; the reason in both `nan_max` and `nan_min` still says numpy's `nanmax`/`nanmin` propagate NaN. No upstream issue found.

See: facts [polars-min-max-nan](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-min-max-nan); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); upstream <https://github.com/pola-rs/polars/issues/17513>; files [`engines/polars/facts/polars-min-max-nan.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-min-max-nan.json).

Found by the Polars characterization reverse pass (2026-11-04): the docstrings and user guide at py-2.1.0 checked against each open fact.

- Checked 2026-11-04 against polars 2.1.0: Docstrings at py-2.1.0 (expr.py `nan_max` and `nan_min` both say `nanmax`). Main at 35a2cb73: expr.py and series.py say `nanmax` in `nan_max` and `nanmin` in `nan_min`, with the same reason. Duplicate search for "nan_min docstring nanmax": only \#17513 (related).
- Checked 2026-11-07 against polars 2.1.0, polars main 8dcc6b28: triage: docstring read on main


## PL-11: The documentation of `Expr.quantile` …


Project: Polars 2.1.0; status: confirmed; kind: bug.


The documentation of `Expr.quantile` (https://docs.pola.rs/api/python/stable/reference/expressions/api/polars.Expr.quantile.html, py-polars/src/polars/expr/expr.py#L4813-L4830 at py-2.1.0) says "If a single float, returns a single f64 value per row." and "If a list of floats, returns a list of f64 values per row".

The result type is `moment_dtype` (crates/polars-plan/src/plans/aexpr/function_expr/schema.rs#L689-L704): `Float32` and `Float16` keep their type, `Date` gives `Datetime(us)`, and other numeric types give `Float64`.

Reproduction:

- import polars as pl from datetime import date lf = pl.LazyFrame({"a": pl.Series(\[1.0, 2.0, 3.0, 4.0\], dtype=pl.Float32)}) lf.select(pl.col("a").quantile(0.4, "linear")).collect().schema \# Schema({'a': Float32}) pl.LazyFrame({"d": \[date(2020, 1, 1), date(2020, 1, 2)\]}).select(pl.col("d").quantile(0.5)).collect().schema \# Schema({'d': Datetime(time_unit='us', time_zone=None)})

How sverify handles it:

- Nothing to work around: sverify follows the engine's behaviour, which the facts record. The fix is in Polars's documentation. Suggested wording: "returns one value per row: Float32 for Float32 input, Float64 for other numeric input, and the temporal type for temporal input (Date gives Datetime)".

Status: A bug in the documentation. Reproduces on Polars 2.1.0 ([quantile](../reference/sql.Dialect.md#sverify.sql.Dialect.quantile) of `Float32` is `Float32`); the docstring was unchanged on main on 2026-11-04. No upstream issue found.

See: facts [polars-quantile](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-quantile); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`engines/polars/facts/polars-quantile.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-quantile.json).

Found by the Polars characterization reverse pass (2026-11-04): the docstrings and user guide at py-2.1.0 checked against each open fact.

- Checked 2026-11-04 against polars 2.1.0: Probe: `Float32` \[1, 2, 3, 4\] `quantile(0.4, 'linear')` and `median()` are `Float32` on both engines; `Date` `quantile(0.5)` is `Datetime(us)`. Main at 35a2cb73: expr.py#L4829 still says "returns a single f64 value per row". Duplicate search for "quantile Float32 dtype docs" and "quantile returns f64": no matching issue.
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


## PL-12: The documentation of `list.get` …


Project: Polars 2.1.0; status: confirmed; kind: bug.


The documentation of `list.get` (https://docs.pola.rs/api/python/stable/reference/expressions/api/polars.Expr.list.get.html, py-polars/src/polars/expr/list.py#L603-L624 at py-2.1.0) says "So index `0` would return the first item of every sublist and index `-1` would return the last item of every sublist if an index is out of bounds, it will return a `None`." The same sentence is in `Series.list.get` (series/list.py#L434), `Expr.arr.get` (expr/array.py#L822) and `Series.arr.get` (series/array.py#L613).

The same docstring's `null_on_oob` says "False -\> raise an error", and its default is `False`: an out-of-range index raises `ComputeError: get index is out of bounds` (crates/polars-ops/src/chunked_array/list/namespace.rs#L320-L338, whose Rust doc comment at L320-L323 has the same stale sentence). The `arr` variants were not probed; their signature has the same default (expr/array.py#L816).

Reproduction:

- import polars as pl pl.LazyFrame({"l": \[\[1\], \[\]\]}).select(pl.col("l").list.get(0)).collect() \# ComputeError: get index is out of bounds pl.LazyFrame({"l": \[\[1\], \[\]\]}).select(pl.col("l").list.get(0, null_on_oob=True)).collect().rows() \# \[(1,), (None,)\]

How sverify handles it:

- Nothing to work around: sverify follows the engine's behaviour, which the facts record. The fix is in Polars's documentation. Suggested fix: drop the sentence, or say "if an index is out of bounds, it raises, or returns `None` with `null_on_oob=True`".

Status: A bug in the documentation. Reproduces on Polars 2.1.0 (an out-of-range `list.get` raises `ComputeError`); the sentence was unchanged on main on 2026-11-04. No upstream issue found.

See: facts [polars-list-index](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-list-index); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`engines/polars/facts/polars-list-index.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-list-index.json).

Found by the Polars characterization reverse pass (2026-11-04): the docstrings and user guide at py-2.1.0 checked against each open fact.

- Checked 2026-11-04 against polars 2.1.0: Repro on both engines (POLARS_IDEAL_MORSEL_SIZE=64). Main at 35a2cb73: expr/list.py#L616 still says "it will return a `None`". Duplicate search for "list.get out of bounds docs None" and "list.get null_on_oob docstring": no matching issue.
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


## PL-13: The documentation of `pl.when` …


Project: Polars 2.1.0; status: not a bug; kind: bug.


The documentation of `pl.when` (https://docs.pola.rs/api/python/stable/reference/expressions/api/polars.when.html, py-polars/src/polars/functions/whenthen.py#L48-L51 and \#L80 at py-2.1.0) says "Polars computes all expressions passed to `when-then-otherwise` in parallel and filters afterwards. This means each expression must be valid on its own" and "Note that `when-then` always executes all expressions."

An elementwise branch is evaluated with its input columns masked to NULL on the rows its condition excludes (crates/polars-expr/src/expressions/ternary.rs#L110-L203), on both engines, so a strict cast in such a branch does not raise there. Polars's own tests pin the masking (py-polars/tests/unit/functions/test_when_then.py#L916-L960). The masking has limits the docs could state: non-elementwise branches, branches under `group_by().agg` or `over`, and a subexpression that common-subexpression elimination hoists out of two branches (PL-6).

Reproduction:

- import polars as pl pl.LazyFrame({"x": \["1", "a"\]}).select( pl.when(pl.col("x") == "1").then(pl.col("x").cast(pl.Int64)) ).collect().rows() \# \[(1,), (None,)\] on both engines; the docs predict an InvalidOperationError

How sverify handles it:

- sverify relies on the masking for elementwise branches (polars-exec-when-eager) and on the facts' limits for the rest. The fix is in Polars's documentation: document the masking and its limits, or state that it is not guaranteed.

Status: not a bug: the docs are stricter than the code, so a reader who follows them is safe, and the masking is pinned by Polars's own tests. The facts below record what the code does. Related: [\#25457](https://github.com/pola-rs/polars/issues/25457) (open) asks to clarify the same paragraph.

See: facts [polars-exec-when-eager](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-exec-when-eager), [polars-exec-cse-hoist](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-exec-cse-hoist); issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); upstream <https://github.com/pola-rs/polars/issues/25457>; files [`engines/polars/facts/polars-exec-when-eager.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-exec-when-eager.json), [`engines/polars/facts/polars-exec-cse-hoist.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-exec-cse-hoist.json).

Found by the Polars characterization reverse pass (2026-11-04): the docstrings and user guide at py-2.1.0 checked against each open fact.

- Checked 2026-11-04 against polars 2.1.0: Repro on both engines (POLARS_IDEAL_MORSEL_SIZE=64). Main at 35a2cb73: whenthen.py#L49 and \#L80 keep the warning. Duplicate search for "when then docs computes all expressions": \#25457 (open, related: an aggregation in a branch computed over all rows).
- Checked 2026-11-07 against polars 2.1.0: triage: classified


## PL-14: On the streaming engine, `group_by` on one plain input column over a frame of one row whose value is NULL …


Project: Polars 2.1.0; status: confirmed; kind: bug.


On the streaming engine, `group_by` on one plain input column over a frame of one row whose value is NULL gives `var(ddof=0)` and `std(ddof=0)` 0.0 for that group, where a group with no non-null values should be null, as the in-memory engine and the ungrouped streaming query give. A computed key (`with_columns(k=pl.col("g")).group_by("k")`), two keys, a second NULL row or another group beside it give null.

Reproduction:

- import polars as pl lf = pl.LazyFrame({"g": \[0\], "x": \[None\]}, schema={"g": pl.Int64, "x": pl.Float64}) q = lf.group_by("g").agg(pl.col("x").var(ddof=0), pl.col("x").std(ddof=0).alias("s")) print(q.collect(engine="streaming").rows()) \# \[(0, 0.0, 0.0)\] print(q.collect(engine="in-memory").rows()) \# \[(0, None, None)\]

How sverify handles it:

- Not reached by sverify: its translation groups by computed key columns (`__sv_g0`, …, `polars_engine`'s aggregate), which give null. Checked through `sverify.verify(...).run(con, "polars")` with a one-row NULL `DOUBLE`, `BIGINT` and `INT` column: NULL, as DuckDB. A translation that grouped by the input column itself would need a count check.

Status: Reproduces on Polars 2.1.0, the latest release, streaming engine only, when the group key is one input column taken as it is. Not checked against main. No upstream issue found (searched streaming var/std of a null group).

See: facts [polars-var-std-streaming](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/polars-facts.md#polars-var-std-streaming); issues [\#918](https://github.com/AlexanderNenninger/substrait-lean/issues/918); files [`python/tools/sverify_dev/probe_statistics.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/probe_statistics.py), [`engines/polars/facts/polars-var-std-streaming.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/polars/facts/polars-var-std-streaming.json).

Found by sverify_dev.probe_statistics (statistics evidence session for \#918 Part B, 2026-11-07): the n0 case, grouped, on the streaming engine.

- Checked 2026-11-07 against polars 2.1.0: Streaming 0.0 with one plain key column; in memory null; computed key, two keys, two NULL rows, or one NULL row beside a group with a value: null; ungrouped null; through sverify null. `var(ddof=1)` is null in every case.
- Checked 2026-11-07 against polars 2.1.0: triage: repro run on 2.1.0; pola-rs/polars searched


# SQLGlot


## SG-1: `qualify` resolves a name in `WHERE`/`GROUP BY`/`HAVING` that is both an input column and an output alias …


Project: SQLGlot 30.27.0; status: fixed upstream; fixed in 30.30.0.


`qualify` resolves a name in `WHERE`/`GROUP BY`/`HAVING` that is both an input column and an output alias as the **alias**; DuckDB resolves it as the **column**.

Reproduction:

- `select a + 1 as a from t group by a having a = 42` with `t(a) = [42]`: DuckDB returns 43, the qualified tree returns nothing.

How sverify handles it:

- The lift refuses such names (#252, b387dcd).

Status: fixed upstream in 30.30.0 ([\#8887](https://github.com/tobymao/sqlglot/issues/8887), PR [\#8898](https://github.com/tobymao/sqlglot/pull/8898)); the repro gives the input column on 30.30.0.

See: upstream <https://github.com/tobymao/sqlglot/issues/8887>, <https://github.com/tobymao/sqlglot/pull/8898>; pull requests [\#252](https://github.com/AlexanderNenninger/substrait-lean/pull/252).

Found by sqllogictest replay through the lift (#252).

- Checked 2026-11-03 against sqlglot 30.29.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, sqlglot main main bdaf7d1, duckdb 2.0.0: repro on 30.27.0, 30.29.0 and main
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0


## SG-2: Transpiling between dialects keeps the text of an operator whose meaning differs: \`transpile("select 7/2", …


Project: SQLGlot 30.27.0; status: not a bug.


Transpiling between dialects keeps the text of an operator whose meaning differs: `transpile("select 7/2", read="postgres", write="duckdb")` gives `SELECT 7 / 2` (3 in Postgres, 3.5 in DuckDB). With a schema plus `annotate_types`, it becomes `CAST(TRUNC(a / b) AS BIGINT)` (right value, BIGINT where Postgres gives INTEGER).

Reproduction:

- as stated in the summary

How sverify handles it:

- sverify never uses SQLGlot's transpiler for semantics (#231); the lift's profiles decide. May be a known limitation upstream, not a bug: check their docs and issues first.

Status: not a bug: out of scope upstream ([\#8531](https://github.com/tobymao/sqlglot/issues/8531), [comment](https://github.com/tobymao/sqlglot/pull/8532#issuecomment-6035457336)). Unchanged on 30.29.0 and main (bdaf7d1, 2026-11-04).

See: issues [\#231](https://github.com/AlexanderNenninger/substrait-lean/issues/231); upstream <https://github.com/tobymao/sqlglot/issues/8531>, <https://github.com/tobymao/sqlglot/pull/8532#issuecomment-6030704299>, <https://github.com/tobymao/sqlglot/pull/8532#issuecomment-6035457336>.

Found by \#231 findings.

- Checked 2026-11-03 against sqlglot 30.29.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, sqlglot main main bdaf7d1, duckdb 2.0.0: repro on 30.27.0, 30.29.0 and main


## SG-3: DuckDB → DataFusion transpiling rewrites some functions with another meaning: `strftime`, top-n \`min(x, …


Project: SQLGlot 30.27.0; status: fixed upstream; fixed in 30.30.0.


DuckDB → DataFusion transpiling rewrites some functions with another meaning: `strftime`, top-n `min(x, n)`, `POSITIONAL`/`ASOF` joins, `TRY`. Only the top-n `min`/`max` part is filed (#8888) and re-checked; the other cases were not re-checked on 2026-11-04.

Reproduction:

- see `tools/sverify_dev/slt.py`'s refusal list

How sverify handles it:

- Obsolete for sverify: the replay no longer transpiles (#264). File only if still present upstream.

Status: The filed part, top-n `min(x, n)`, fixed upstream in 30.30.0 ([\#8888](https://github.com/tobymao/sqlglot/issues/8888), PR [\#8896](https://github.com/tobymao/sqlglot/pull/8896)): writing it to a dialect without top-n warns. The other cases (`strftime`, `POSITIONAL`/`ASOF`, `TRY`) need a DataFusion dialect, which SQLGlot does not have, so there is nothing to report.

See: upstream <https://github.com/tobymao/sqlglot/issues/8541>, <https://github.com/tobymao/sqlglot/issues/8888>, <https://github.com/tobymao/sqlglot/pull/8896>; pull requests [\#201](https://github.com/AlexanderNenninger/substrait-lean/pull/201), [\#264](https://github.com/AlexanderNenninger/substrait-lean/pull/264); files [`python/tools/sverify_dev/slt.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/slt.py).

Found by sqllogictest replay (#201).

- Checked 2026-11-03 against sqlglot 30.29.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, sqlglot main main bdaf7d1, duckdb 2.0.0: top-n case on 30.27.0, 30.29.0 and main
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0


## SG-4: The tokenizer reads every underscore in a number as a digit separator


Project: SQLGlot 30.22.0; status: fixed upstream; fixed in 30.30.0.


The tokenizer reads every underscore in a number as a digit separator. DuckDB reads only an underscore between two digits so; anywhere else it starts an alias.

Reproduction:

- `SELECT 1__2` is 1 (named `__2`) in DuckDB, 12 in SQLGlot; `SELECT 1._5` is 1 (named `_5`), 1.5 in SQLGlot. `1_000` agrees.

How sverify handles it:

- The lift refuses a number with an underscore not between two digits (`_check_numbers`).

Status: fixed upstream in 30.30.0 ([\#8889](https://github.com/tobymao/sqlglot/issues/8889), PR [\#8892](https://github.com/tobymao/sqlglot/pull/8892)); the repro matches DuckDB on 30.30.0.

See: upstream <https://github.com/tobymao/sqlglot/issues/8889>, <https://github.com/tobymao/sqlglot/pull/8892>; files [`python/src/sverify/sql_lift/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql_lift/_base.py).

Found by sqllogictest replay through the lift, `parser/digit_separators.test`, `parser/unquoted_underscore_digit_identifiers.test`.

- Checked 2026-11-03 against sqlglot 30.29.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, sqlglotc 30.29.0, sqlglot main main bdaf7d1, duckdb 2.0.0: repro on 30.22.0, 30.29.0 (pure Python and sqlglotc) and main (pure Python)
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0


## SG-5: `qualify` expands `t.*` of the right table of a `JOIN … USING` without the `USING` columns; DuckDB keeps …


Project: SQLGlot 30.22.0; status: fixed upstream; fixed in 30.30.0.


`qualify` expands `t.*` of the right table of a `JOIN … USING` without the `USING` columns; DuckDB keeps them in `t.*` (only `*` shows them once).

Reproduction:

- `SELECT a.*, b.* FROM a JOIN b USING (i)`: DuckDB gives 4 columns, the qualified tree 3.

How sverify handles it:

- The lift refuses `t.*` with `USING` (`_check_using_stars`).

Status: fixed upstream in 30.30.0 ([\#8890](https://github.com/tobymao/sqlglot/issues/8890), PR [\#8893](https://github.com/tobymao/sqlglot/pull/8893)); the repro keeps the `USING` columns in `t.*` on 30.30.0.

See: upstream <https://github.com/tobymao/sqlglot/issues/8890>, <https://github.com/tobymao/sqlglot/pull/8893>; files [`python/src/sverify/sql_lift/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql_lift/_base.py).

Found by replay, `join/empty_joins.test`.

- Checked 2026-11-03 against sqlglot 30.29.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, sqlglot main main bdaf7d1, duckdb 2.0.0: repro on 30.22.0, 30.29.0 and main
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0


## SG-6: DuckDB's `TABLE t` (`SELECT * FROM t`) does not parse: as a set operation's operand it fails, and on its …


Project: SQLGlot 30.22.0; status: fixed upstream; fixed in 30.30.0.


DuckDB's `TABLE t` (`SELECT * FROM t`) does not parse: as a set operation's operand it fails, and on its own it parses as an alias.

Reproduction:

- `SELECT 1 EXCEPT ALL TABLE t`: "Required keyword: 'expression' missing for Except"; `(TABLE a EXCEPT ALL TABLE b)`: "Expecting )"; `TABLE t` gives `Alias(Column)`.

How sverify handles it:

- The lift and the replay write it out as `(SELECT * FROM t)` on SQLGlot's own tokens before parsing (`sql_lift.expand_table_shorthand`, \#344).

Status: fixed upstream in 30.30.0 ([\#8891](https://github.com/tobymao/sqlglot/issues/8891), PR [\#8897](https://github.com/tobymao/sqlglot/pull/8897)); `TABLE t` parses as `SELECT * FROM t` on 30.30.0.

See: issues [\#344](https://github.com/AlexanderNenninger/substrait-lean/issues/344); upstream <https://github.com/tobymao/sqlglot/issues/8891>, <https://github.com/tobymao/sqlglot/pull/8897>; files [`python/src/sverify/sql_lift/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql_lift/_base.py), [`python/tests/test_sql_lift_relations.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_sql_lift_relations.py).

Found by sqllogictest replay through the lift (#344), `setops/`.

- Checked 2026-11-03 against sqlglot 30.29.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, sqlglot main main bdaf7d1, duckdb 2.0.0: repro on 30.22.0, 30.29.0 and main; postgres/mysql on 30.29.0 and main
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0


## SG-7: From 30.18, `Drop` reads its names from `expressions`, and one given as `this` is not written


Project: SQLGlot 30.18.0-30.29.0; status: fixed upstream; fixed in the Ibis release after 12.0.0 (unreleased; on main since f73d329).


From 30.18, `Drop` reads its names from `expressions`, and one given as `this` is not written. Ibis 12.0.0 passes `this`, so its DuckDB `create_table`, which drops a temporary view, fails. Ibis 12 allows any `sqlglot>=23.4`.

Reproduction:

- `sge.Drop(kind="VIEW", this="t", exists=True).sql("duckdb")` is `DROP VIEW IF EXISTS` (30.17: `DROP VIEW IF EXISTS t`); `ibis.duckdb.connect().create_table("x", pa.table({"a": [1]}))` fails with DuckDB's "syntax error at or near EXISTS".

How sverify handles it:

- sverify requires `sqlglot>=30.8.0,<30.18` (#442, \#1485). Development stays on 30.22 for fakesnow (`[tool.uv] override-dependencies`), the wheel's tests run 30.17, and the lift reads both versions' GROUP BY. File with Ibis.

Status: Fixed on Ibis main by [\#12104](https://github.com/ibis-project/ibis/pull/12104) (f73d329, 2026-11-02), not released: Ibis 12.0.0 is the latest release. The report, [ibis#12124](https://github.com/ibis-project/ibis/issues/12124), is still open.

See: issues [\#442](https://github.com/AlexanderNenninger/substrait-lean/issues/442); upstream <https://github.com/ibis-project/ibis/issues/12124>, <https://github.com/ibis-project/ibis/pull/12104>, <https://github.com/ibis-project/ibis/issues/12101>; files [`python/pyproject.toml`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/pyproject.toml).

Found by homelab cycling demo (#442).

- Checked 2026-11-03 against sqlglot 30.29.0, ibis-framework 12.0.0: against the latest releases
- Checked 2026-11-04 against sqlglot 30.29.0, ibis-framework 12.0.0, ibis main main f73d329, sqlglot main main bdaf7d1, duckdb 1.5.6: Ibis 12.0.0 with sqlglot 30.17.0/30.18.0/30.29.0/main; Ibis main with sqlglot 30.29.0
- Checked 2026-11-07 against sqlglot 30.30.0, ibis-framework 12.0.0: triage: release and issue state checked


## SG-8: In the DuckDB dialect, an interval string of one unit followed by `ago` loses the `ago`: \`INTERVAL '1 day …


Project: SQLGlot 30.17.0-30.29.0; status: confirmed.


In the DuckDB dialect, an interval string of one unit followed by `ago` loses the `ago`: `INTERVAL '1 day ago'` reads as `INTERVAL '1' DAY`, a positive interval, where DuckDB negates it. A string of several units keeps its text (`INTERVAL '2 days 3 hours ago'`).

Reproduction:

- ``` python
  import sqlglot
  sqlglot.parse_one("SELECT INTERVAL '1 day ago'", read="duckdb").sql("duckdb")
  ```

- observed: `SELECT INTERVAL '1' DAY`; DuckDB 2.0.0 gives `SELECT INTERVAL '1 day ago'` as `-1 day`.

How sverify handles it:

- The SQL lift refuses an INTERVAL string with `ago`, from the tokens, before parsing (`_check_intervals`, \#626)

Status: Reproduces on 30.30.0, the latest release; main (b99f5d58b1, 2026-11-07) has no handling of `ago` in the DuckDB dialect, read in the source. No upstream issue found.

See: issues [\#626](https://github.com/AlexanderNenninger/substrait-lean/issues/626); files [`python/src/sverify/sql_lift/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql_lift/_base.py), [`python/tests/test_sql_lift_temporal.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_sql_lift_temporal.py).

Found by the characterization pipeline's round 3 (DuckDB's `test_interval.test` L93 replayed through `sverify_dev.slt`).

- Checked 2026-11-04 against sqlglot 30.29.0, duckdb 2.0.0: also 30.17.0 and 30.22.0
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0; main read; tobymao/sqlglot searched


## SG-9: DuckDB's `agg(x) EXPORT_STATE` modifier parses as the column alias `EXPORT_STATE` of the aggregate's value


Project: SQLGlot 30.22.0; status: confirmed.


DuckDB's `agg(x) EXPORT_STATE` modifier parses as the column alias `EXPORT_STATE` of the aggregate's value.

Reproduction:

- `sqlglot.parse_one("SELECT sum(i) EXPORT_STATE FROM t", read="duckdb")` gives `Alias(this=Sum(i), alias=EXPORT_STATE)`; DuckDB returns the aggregate's state (a struct), not its value.

How sverify handles it:

- The lift refuses an unquoted alias named EXPORT_STATE (`sql_lift._base._check_export_state`).

Status: Reproduces on 30.30.0, the latest release; main (b99f5d58b1, 2026-11-07) has no `EXPORT_STATE` in the DuckDB dialect or the parser, read in the source. No upstream issue found.

See: issues [\#810](https://github.com/AlexanderNenninger/substrait-lean/issues/810); files [`python/src/sverify/sql_lift/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql_lift/_base.py), [`python/tests/test_sql_lift_aggregates.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_sql_lift_aggregates.py).

Found by sqllogictest replay through the lift (#810), `aggregate/aggregate_state_export/ordered_aggregate_export_state.test`.

- Checked 2026-11-06 against sqlglot 30.22.0, duckdb 2.0.0: repro on the pinned release
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0; main read; tobymao/sqlglot searched


## SG-10: In the DuckDB dialect, the operator `~` reads as `RegexpFullMatch`, which writes `REGEXP_FULL_MATCH(s, p)`


Project: SQLGlot 30.22.0; status: fixed upstream; fixed in 30.30.0.


In the DuckDB dialect, the operator `~` reads as `RegexpFullMatch`, which writes `REGEXP_FULL_MATCH(s, p)`. DuckDB 2.0's `~` matches anywhere in the string, as `regexp_matches` does (its setting `regex_match_operator_semantics` chooses), so `'abc' ~ 'b'` is true in DuckDB and false as SQLGlot reads it. `!~` likewise.

Reproduction:

- ``` python
  import sqlglot
  sqlglot.transpile("SELECT 'abc' ~ 'b'", read="duckdb", write="duckdb")
  ```

- observed: `["SELECT REGEXP_FULL_MATCH('abc', 'b')"]`; DuckDB 2.0.0 gives `SELECT 'abc' ~ 'b'` as `true` and `SELECT regexp_full_match('abc', 'b')` as `false`.

How sverify handles it:

- The SQL lift refuses `~` and `!~` between two operands, from the tokens, before parsing (`_check_regex_operators`); `regexp_matches` and `regexp_full_match` written as functions lift (#808).

Status: fixed upstream in 30.30.0 by PR [\#8840](https://github.com/tobymao/sqlglot/pull/8840) ("parse ~ as a partial regex match from DuckDB 2.0"): `'abc' ~ 'b'` reads as `REGEXP_MATCHES` on 30.30.0.

See: issues [\#808](https://github.com/AlexanderNenninger/substrait-lean/issues/808); upstream <https://github.com/tobymao/sqlglot/pull/8840>; files [`python/src/sverify/sql_lift/_base.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/sql_lift/_base.py), [`python/tests/test_sql_lift_strings.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_sql_lift_strings.py).

Found by the replay of DuckDB's sqllogictests (`function/string/regex_operators.test` L11, `test_similar_to.test` L87) through `sverify_dev.slt`, on \#894.

- Checked 2026-11-06 against sqlglot 30.22.0, duckdb 2.0.0
- Checked 2026-11-07 against sqlglot 30.30.0, sqlglot main b99f5d58b1: triage: repro run on 30.30.0; tobymao/sqlglot searched


# Spark


## SP-1: `-x` of a `DECIMAL` with more than 34 significant digits rounds it to 34 digits, half to even, silently: …


Project: Spark 4.3.0; status: filed; kind: bug.


`-x` of a `DECIMAL` with more than 34 significant digits rounds it to 34 digits, half to even, silently: `-CAST('12345678901234567890123456789012345678' AS DECIMAL(38,0))` is -12345678901234567890123456789012350000. `abs(x)` negates a negative `x` the same way and returns a positive one unchanged. `0 - x` is exact up to a scale of 6.

At 10³⁸ - 1 the rounding reaches 10³⁸, which does not fit `DECIMAL(38,0)`, so `-x` raises `NUMERIC_VALUE_OUT_OF_RANGE` even with ANSI off. `Decimal.unary_-` (sql/api/…/types/Decimal.scala#L567-L575) builds `-decimalVal` on a Scala `BigDecimal`, which rounds to its default `MathContext.DECIMAL128` (34 digits, `HALF_EVEN`); [abs](../reference/types.Within.md#sverify.types.Within.abs) calls it for a negative value.

Reproduction:

- SELECT CAST(-a AS STRING), CAST(abs(-a) AS STRING), CAST(0 - a AS STRING) FROM VALUES (CAST('12345678901234567890123456789012345678' AS DECIMAL(38,0))) AS s(a); - -12345678901234567890123456789012350000, 12345678901234567890123456789012350000, -12345678901234567890123456789012345678 SELECT -CAST('99999999999999999999999999999999999999' AS DECIMAL(38,0)); - NUMERIC_VALUE_OUT_OF_RANGE, with spark.sql.ansi.enabled true or false

How sverify handles it:

- The Spark profile (#739) writes `negate` of a `DECIMAL(p,s)` as `-x` up to 34 digits and as `0 - x` past them, with `0` a `DECIMAL(1,0)`, where its type keeps the scale: up to 37 digits, or 38 at a scale of 6 or less (`SparkDialect.decimal_neg`); [abs](../reference/types.Within.md#sverify.types.Within.abs) as `CASE WHEN x < 0 THEN <that> ELSE x END`. A `DECIMAL(38,s)` with `s > 6` is refused, naming SP-1: with precision loss on (the default, which the profile requires) `0 - x` needs 39 digits and drops one of scale. `Spark.decimal_negate_sub` (engines/spark/Sverify/Spark/Shims.lean) proves the choice. The fix upstream is to negate the Java `BigDecimal` (`decimalVal.underlying.negate()`), which is exact.

Status: Reproduces on Spark 4.3.0 in both ANSI modes, interpreted and codegen. SPARK-45438 (open since 2023, Scala 2.13 builds) reports the raise for `-x` and `abs(x)` at the largest 38-digit decimal; the silent rounding of any decimal past 34 significant digits is the same cause and is not in it. Source at v4.3.0 (98bc0212): `Decimal.unary_-` still negates the Scala `BigDecimal`, whose `MathContext` is `DECIMAL128`.

See: facts [spark-decimal-negate](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-decimal-negate); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738), [\#739](https://github.com/AlexanderNenninger/substrait-lean/issues/739); upstream <https://issues.apache.org/jira/browse/SPARK-45438>; files [`engines/spark/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/probes/probes.json), [`engines/spark/facts/spark-decimal-negate.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-decimal-negate.json), [`engines/spark/probes/fuzz.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/probes/fuzz.json), [`engines/spark/src/sverify_spark/dialect.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/src/sverify_spark/dialect.py), [`engines/spark/Sverify/Spark/Shims.lean`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/Sverify/Spark/Shims.lean), [`engines/spark/tests/test_spark_decimal.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/tests/test_spark_decimal.py).

Found by the Spark characterization (#738): sverify_dev.probe_spark, then a manual repro of `decimal-overflow-subtract`.

- Checked 2026-11-05 against spark 4.3.0 (pyspark 4.3.0, Java 21.0.12, Linux x86_64): probes decimal-negate-34-digits and decimal-negate-max of engines/spark/probes/probes.json, both ANSI modes, folded and codegen. Source at v4.3.0: Decimal.scala#L567-L575, arithmetic.scala#L70. JIRA search (project SPARK) for "unary minus decimal precision", "negate decimal 38", "Decimal unary\_- MathContext", "abs decimal precision loss": SPARK-45438 only.
- Checked 2026-11-05 against spark 4.3.0 (pyspark 4.3.0, Java 21.0.12, Linux x86_64): sverify_dev.spark_fuzz decimal_negate (engines/spark/probes/fuzz.json): random DECIMAL(38,0) and DECIMAL(38,10) values, ties at 34 digits among them, both ANSI modes, folded and codegen. Ties round half to even; abs of a positive value is exact.


## SP-2: `date_add(d, n)` adds the days as `Int`s with no overflow check (`DateAdd.nullSafeEval`: `start + d`), so …


Project: Spark 4.3.0; status: filed; kind: bug.


`date_add(d, n)` adds the days as `Int`s with no overflow check (`DateAdd.nullSafeEval`: `start + d`), so a result past 2³¹ - 1 days wraps to a valid but wrong date: `date_add(DATE'2024-01-01', 2147483647)` is `-5877587-06-21`, with ANSI on or off. Adding months, intervals to timestamps and `timestampadd` raise `DATETIME_OVERFLOW` instead.

Reproduction:

- SELECT CAST(date_add(DATE'2024-01-01', 2147483647) AS STRING); - -5877587-06-21 (spark.sql.ansi.enabled true or false)

How sverify handles it:

- The reference raises outside 0001-01-01 … 9999-12-31 (`date_range`, \#251), so the Spark profile needs a range guard on the day count before `date_add`, or computes the date from `BIGINT` days. The fix upstream is `Math.addExact` with `DATETIME_OVERFLOW`, as SPARK-59859 proposes.

Status: Reproduces on Spark 4.3.0 in both ANSI modes, interpreted and codegen. Filed upstream as SPARK-59859 (open, 2026-09-29), which describes the same wrap for `date_add`, `date_sub`, `date ± int` and `try_add`.

See: facts [spark-date-range](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-date-range); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738), [\#251](https://github.com/AlexanderNenninger/substrait-lean/issues/251); upstream <https://issues.apache.org/jira/browse/SPARK-59859>; files [`engines/spark/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/probes/probes.json), [`engines/spark/facts/spark-date-range.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-date-range.json).

Found by the Spark characterization (#738): sverify_dev.probe_spark, probe date-range-far.

- Checked 2026-11-05 against spark 4.3.0 (pyspark 4.3.0, Java 21.0.12, Linux x86_64): probe date-range-far, both ANSI modes, folded and codegen. Source at v4.3.0: datetimeExpressions.scala#L524-L545. JIRA search for "date_add overflow", "date_add integer overflow": SPARK-59859 (open), and SPARK-60910 for `datediff`.


## SP-3: Adding an interval to a timestamp near the end of the microsecond range raises a bare …


Project: Spark 4.3.0; status: confirmed; kind: bug.


Adding an interval to a timestamp near the end of the microsecond range raises a bare `java.lang.ArithmeticException: long overflow` with no error class or SQLSTATE, where `timestampadd` and date arithmetic raise `DATETIME_OVERFLOW`. Clients that sort errors by class (sverify's runner maps classes to issues) cannot tell it from an internal failure.

Reproduction:

- SELECT TIMESTAMP_NTZ'+294247-01-10 04:00:54.775807' + INTERVAL 1 DAY; - java.lang.ArithmeticException: long overflow (no error class), ANSI on or off SELECT timestampadd(YEAR, 300000, TIMESTAMP'9999-12-31 23:59:59'); - \[DATETIME_OVERFLOW\] Datetime operation overflow

How sverify handles it:

- No workaround needed for results: the reference raises far earlier (`date_range`, 9999-12-31), so a guarded plan never reaches it. The fix upstream is to wrap the overflow in `DATETIME_OVERFLOW` in `DateTimeUtils.timestampAddInterval`.

Status: Reproduces on Spark 4.3.0, the latest release, in both ANSI modes; main not read. No issue for the missing error class: SPARK-54836 (open) asks for the timestamp's value in the same `ArithmeticException`.

See: facts [spark-date-range](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-date-range); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738); files [`engines/spark/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/probes/probes.json), [`engines/spark/facts/spark-date-range.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-date-range.json).

Found by the Spark characterization (#738): sverify_dev.probe_spark, probe timestamp-overflow.

- Checked 2026-11-05 against spark 4.3.0 (pyspark 4.3.0, Java 21.0.12, Linux x86_64): probe timestamp-overflow, both ANSI modes, folded and codegen. JIRA search for "timestamp interval long overflow ArithmeticException": SPARK-54836 only.
- Checked 2026-11-07 against pyspark 4.3.0: triage: repro run on 4.3.0; ASF JIRA searched


## SP-4: An invalid constant regex (`'a' RLIKE '('`) raises `INVALID_PARAMETER_VALUE.PATTERN` on the interpreted …


Project: Spark 4.3.0; status: confirmed; kind: bug.


An invalid constant regex (`'a' RLIKE '('`) raises `INVALID_PARAMETER_VALUE.PATTERN` on the interpreted path and a bare `java.util.regex.PatternSyntaxException: Unclosed group` without an error class on the codegen path, so the error a user sees depends on how the optimizer ran the query.

Reproduction:

- SET spark.sql.optimizer.excludedRules=org.apache.spark.sql.catalyst.optimizer.ConvertToLocalRelation,org.apache.spark.sql.catalyst.optimizer.ConstantFolding; SELECT s RLIKE '(' FROM VALUES ('a') AS t(s); - java.util.regex.PatternSyntaxException: Unclosed group near index 1 RESET spark.sql.optimizer.excludedRules; SELECT s RLIKE '(' FROM VALUES ('a') AS t(s); - \[INVALID_PARAMETER_VALUE.PATTERN\]

How sverify handles it:

- sverify writes constant patterns it has checked (#50), so no plan reaches it; the probe records it under spark-regex. The fix upstream is to compile the constant pattern in codegen through the same helper that wraps the error.

Status: Reproduces on Spark 4.3.0, the latest release: `INVALID_PARAMETER_VALUE.PATTERN` interpreted, a bare `PatternSyntaxException` through codegen; main not read. No upstream issue found in ASF JIRA.

See: facts [spark-regex](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-regex); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738), [\#50](https://github.com/AlexanderNenninger/substrait-lean/issues/50); files [`engines/spark/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/probes/probes.json), [`engines/spark/facts/spark-regex.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-regex.json).

Found by the Spark characterization (#738): sverify_dev.probe_spark, probe string-regex-invalid.

- Checked 2026-11-05 against spark 4.3.0 (pyspark 4.3.0, Java 21.0.12, Linux x86_64): probe string-regex-invalid, both ANSI modes, folded and codegen. JIRA search for "PatternSyntaxException codegen", "rlike PatternSyntaxException", "regexp invalid pattern codegen error class": no match.
- Checked 2026-11-07 against pyspark 4.3.0: triage: repro run on 4.3.0; ASF JIRA searched


## SP-5: `floor` and `ceil` of a double return `BIGINT`


Project: Spark 4.3.0; status: confirmed; kind: bug.


`floor` and `ceil` of a double return `BIGINT`. Under ANSI they raise `ARITHMETIC_OVERFLOW` for ±inf and values past 64 bits, but return 0 for NaN, where `CAST(NaN AS BIGINT)` raises `CAST_OVERFLOW`. So ANSI mode turns a NaN into a plausible integer silently.

Reproduction:

- SET spark.sql.ansi.enabled=true; SELECT floor(CAST('NaN' AS DOUBLE)), ceil(CAST('NaN' AS DOUBLE)); - 0, 0 SELECT floor(CAST('Infinity' AS DOUBLE)); - \[ARITHMETIC_OVERFLOW\] SELECT CAST(CAST('NaN' AS DOUBLE) AS BIGINT); - \[CAST_OVERFLOW\]

How sverify handles it:

- Substrait's `floor` and `ceil` return the double, so the Spark profile writes them as `CAST(floor(x) AS DOUBLE)` only for finite `x` below 2⁶³ in magnitude, and passes NaN and ±inf through (`CASE WHEN isnan(x) OR abs(x) >= 9.2e18 THEN x ELSE …`). The fix upstream is to raise for NaN under ANSI as the cast does.

Status: Reproduces on Spark 4.3.0, the latest release, with ANSI on (`floor(NaN)` and `ceil(NaN)` are 0); main not read. No upstream issue found in ASF JIRA; SPARK-28135 is about large values, not NaN.

See: facts [spark-round](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-round); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738), [\#739](https://github.com/AlexanderNenninger/substrait-lean/issues/739); files [`engines/spark/probes/probes.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/probes/probes.json), [`engines/spark/facts/spark-round.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-round.json).

Found by the Spark characterization (#738): sverify_dev.probe_spark, probes double-floor-nan and double-floor-inf.

- Checked 2026-11-05 against spark 4.3.0 (pyspark 4.3.0, Java 21.0.12, Linux x86_64): probes double-floor-nan, double-floor-inf, double-floor-ceil, both ANSI modes, folded and codegen. Source at v4.3.0: mathExpressions.scala#L599-L660 (`Floor`, `LongType`). JIRA search for "floor NaN", "floor NaN ansi", "ceil NaN returns 0": no match.
- Checked 2026-11-07 against pyspark 4.3.0: triage: repro run on 4.3.0; ASF JIRA searched


## SP-6: `to_timestamp` of a year past the microsecond range raises a bare \`java.lang.ArithmeticException: long …


Project: Spark 4.3.0; status: confirmed; kind: bug.


`to_timestamp` of a year past the microsecond range raises a bare `java.lang.ArithmeticException: long overflow` with no error class or SQLSTATE, in both ANSI modes. The parser's `extractMicros` multiplies the epoch seconds with `Math.multiplyExact`; under ANSI `parseToTimestampExact` wraps only `DateTimeException` and `ParseException` in an error class, and without ANSI `isParseError` turns only those into NULL, so the overflow escapes both.

Reproduction:

- SELECT to_timestamp('294248', 'y'); - java.lang.ArithmeticException: long overflow (no error class), ANSI on or off

How sverify handles it:

- The profile must treat the timestamp range as a precondition on parsed values or refuse the construct. The reference raises far earlier (`date_range`, 9999-12-31), so a guarded plan never reaches it. The fix upstream is to catch the `ArithmeticException` in `extractMicros` and raise `DATETIME_OVERFLOW`, or NULL under `try_to_timestamp` and without ANSI.

Status: Reproduces on Spark 4.3.0, the latest release, in both ANSI modes; main not read. No upstream issue found in ASF JIRA; related, other functions: SPARK-60073 (`try_make_timestamp`), SPARK-47571 (`date_format`).

See: facts [spark-raise-set](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-raise-set), [spark-date-range](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-date-range); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738); files [`engines/spark/facts/spark-raise-set.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-raise-set.json), [`engines/spark/facts/spark-date-range.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-date-range.json).

Found by Spark's SQL query tests at v4.3.0 (sverify_dev.spark_tests, Spark evidence session): datetime-parsing-invalid.sql.

- Checked 2026-11-05 against spark 4.3.0 golden files at v4.3.0: https://github.com/apache/spark/blob/v4.3.0/sql/core/src/test/resources/sql-tests/results/datetime-parsing-invalid.sql.out#L2-L8 and https://github.com/apache/spark/blob/v4.3.0/sql/core/src/test/resources/sql-tests/results/nonansi/datetime-parsing-invalid.sql.out#L2-L8. Source: https://github.com/apache/spark/blob/v4.3.0/sql/api/src/main/scala/org/apache/spark/sql/catalyst/util/TimestampFormatter.scala#L315-L322 (`Math.multiplyExact`), https://github.com/apache/spark/blob/v4.3.0/sql/catalyst/src/main/java/org/apache/spark/sql/catalyst/expressions/DateTimeExpressionUtils.java#L153-L168 and https://github.com/apache/spark/blob/v4.3.0/sql/catalyst/src/main/scala/org/apache/spark/sql/catalyst/expressions/datetimeExpressions.scala#L2145-L2150 (the exceptions caught).
- Checked 2026-11-07 against pyspark 4.3.0: triage: repro run on 4.3.0; ASF JIRA searched


## SP-7: `TIMESTAMP_SECONDS` of a decimal with more than six fractional digits raises a bare …


Project: Spark 4.3.0; status: confirmed; kind: bug.


`TIMESTAMP_SECONDS` of a decimal with more than six fractional digits raises a bare `java.lang.ArithmeticException: Rounding necessary` with no error class or SQLSTATE, in both ANSI modes, where the same value as a double truncates to microseconds. `decimalToMicros` multiplies by 10⁶ and calls `longValueExact()`; it wraps the exception in `DATETIME_OVERFLOW` only when the value is outside the long range and rethrows it otherwise, in the interpreted and the codegen path.

Reproduction:

- SELECT TIMESTAMP_SECONDS(0.1234567); - java.lang.ArithmeticException: Rounding necessary (no error class), ANSI on or off SELECT TIMESTAMP_SECONDS(0.1234567d); - 1969-12-31 16:00:00.123456

How sverify handles it:

- The profile must treat a decimal argument's scale (at most six fractional digits, or a value that is a whole number of microseconds) as a precondition or refuse the construct. The fix upstream is to truncate or round the decimal as the double path does, or to raise a classed error.

Status: Reproduces on Spark 4.3.0, the latest release, in both ANSI modes; main not read. No upstream issue found in ASF JIRA ("Rounding necessary": none).

See: facts [spark-raise-set](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-raise-set), [spark-timestamp-precision](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-timestamp-precision); issues [\#738](https://github.com/AlexanderNenninger/substrait-lean/issues/738); files [`engines/spark/facts/spark-raise-set.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-raise-set.json), [`engines/spark/facts/spark-timestamp-precision.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-timestamp-precision.json).

Found by Spark's SQL query tests at v4.3.0 (sverify_dev.spark_tests, Spark evidence session): timestamp.sql.

- Checked 2026-11-05 against spark 4.3.0 golden files at v4.3.0: https://github.com/apache/spark/blob/v4.3.0/sql/core/src/test/resources/sql-tests/results/timestamp.sql.out#L675-L681, https://github.com/apache/spark/blob/v4.3.0/sql/core/src/test/resources/sql-tests/results/nonansi/timestamp.sql.out#L647-L653 and the double at https://github.com/apache/spark/blob/v4.3.0/sql/core/src/test/resources/sql-tests/results/timestamp.sql.out#L684-L689. Source: https://github.com/apache/spark/blob/v4.3.0/sql/catalyst/src/main/scala/org/apache/spark/sql/catalyst/expressions/datetimeExpressions.scala#L944-L956 (`longValueExact`, `throw e`) and \#L983-L988 (codegen).
- Checked 2026-11-07 against pyspark 4.3.0: triage: repro run on 4.3.0; ASF JIRA searched


## SP-8: `SparkSession.createDataFrame` of a `pyarrow.Table` whose chunks include an empty one returns only the …


Project: Spark 4.3.0; status: unverified; kind: bug.


`SparkSession.createDataFrame` of a `pyarrow.Table` whose chunks include an empty one returns only the rows before the empty chunk, with no error. `_create_from_arrow_table` splits the table with `to_batches` and sends the batches, empty ones included, to the JVM as one Arrow stream through `PythonSQLUtils.toDataFrame`; the rows after the empty batch do not arrive.

Reproduction:

- import pyarrow as pa from pyspark.sql import SparkSession spark = SparkSession.builder.master('local\[1\]').getOrCreate() b = lambda xs: pa.record_batch({'x': pa.array(xs, pa.int64())}) t = pa.Table.from_batches(\[b(\[1, 2, 3\]), b(\[\]), b(\[4, 5\])\]) spark.createDataFrame(t, 'x BIGINT').count() \# 3, not 5 spark.createDataFrame(t.combine_chunks(), 'x BIGINT').count() \# 5

How sverify handles it:

- `sverify_spark.engine.put_tables` combines the chunks of a table before it goes to `createDataFrame`. The fix upstream is to skip empty batches when serialising, or to read past them on the JVM side.

Status: Reproduces on pyspark 4.3.0 with pyarrow 26.0.1 (local session). Not yet checked against Spark's main, and ASF JIRA not searched.

See: issues [\#1608](https://github.com/AlexanderNenninger/substrait-lean/issues/1608); files [`engines/spark/src/sverify_spark/engine.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/src/sverify_spark/engine.py), [`engines/spark/tests/test_spark_tie_free.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/tests/test_spark_tie_free.py).

Found by A Spark run of `tests/test_touched.py::test_touched_partitions_match_a_full_recompute[1-spark]` (#1608): 31 rows of 33 reached Spark, also on a full recompute..

- Checked 2026-11-18 against pyspark 4.3.0: repro run on a local session (pyarrow 26.0.1): 3 rows, 5 after combine_chunks


## SP-9: With `spark.sql.icu.caseMappings.enabled` (the default) [upper](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.upper) and [lower](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.lower) of a non-ASCII `UTF8_BINARY` …


Project: Spark 4.3.0; status: confirmed; kind: bug.


With `spark.sql.icu.caseMappings.enabled` (the default) [upper](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.upper) and [lower](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.lower) of a non-ASCII `UTF8_BINARY` string go through `CollationAwareUTF8String.toUpperCase(UTF8String)`, documented as "using the ICU root locale rules", and call `UCharacter.toUpperCase(String)` and `toLowerCase(String)`, ICU's default-locale overloads. Under a JVM whose default locale is Turkish or Azeri, `lower('Ié')` is `ıé` and `upper('iÉ')` is `İÉ`; under Lithuanian `lower('Ì')` keeps a dot above. Executors have JVMs of their own, so the same query maps by each executor's locale. A fully ASCII string takes a byte path and is unaffected.

Reproduction:

- Start the JVM with `-Duser.language=tr`: `SELECT lower('Ié'), upper('iÉ');` gives `ıé`, `İÉ`; with `-Duser.language=en` it gives `ié`, `IÉ`. `SELECT lower(collate('Ié', 'UNICODE'))` gives `ié` under both.

How sverify handles it:

- Spark's writer emits `collate(upper(collate(x, 'UNICODE')), 'UTF8_BINARY')` (and [lower](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.lower)) on text not proved ASCII (D51, `spark-case-collated`), which takes the collation's locale. The fix upstream is to pass `ULocale.ROOT` as the javadoc says.

Status: Reproduces on Spark 4.3.0 (and 4.0.1); main not read. The javadoc of `CollationAwareUTF8String.toUpperCase(UTF8String)` and `toLowerCase(UTF8String)` says "using the ICU root locale rules"; the code calls `UCharacter.toUpperCase(String)`, which takes the JVM's default locale. No upstream issue searched yet.

See: facts [spark-case](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-case), [spark-case-collated](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/bugs/other-facts.md#spark-case-collated); files [`engines/spark/facts/spark-case.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-case.json), [`engines/spark/facts/spark-case-collated.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/engines/spark/facts/spark-case-collated.json).

Found by the D51 case-mapping probes (sverify_dev.case_tables -spark-setting).

- Checked 2026-11-18 against pyspark 4.3.0, openjdk 21.0.13: https://github.com/apache/spark/blob/v4.3.0/common/unsafe/src/main/java/org/apache/spark/sql/catalyst/util/CollationAwareUTF8String.java#L392-L443 (javadoc at L392, `UCharacter.toUpperCase(target.toValidString())` at L406); probes in engines/spark/probes/case-tables-settings.json (JVM locales tr, az, lt)


# Substrait


## ST-13: Thirteen function test cases expect values their own inputs do not give


Project: Substrait 0.106.0 to main@a4d8e00342d0; status: confirmed; kind: bug.


Thirteen function test cases expect values their own inputs do not give. `variance` and `std_dev` (eleven cases): the sample variance of -5, -3, -1, 1, 3, 5 is 70 / 5 = 14, the cases say 15.166666666666666; the sample variance of 0, 25, 50, 75, 100 is 1562.5 and the population variance 1250, the cases say 1681.25 and 1345.0; the sample variance of 1.1 … 5.5 is 3.025, the cases say 3.03; the `std_dev` cases are the square roots of the same wrong values. `multiply(-13::i8, -10::i8) [overflow:SATURATE]` is 130, which saturates to 127, and the case says -128. `shift_left(301989888::i64, 8::i32)` is 0x12000000 \<\< 8 = 77309411328, and the case says 19791209299968, a shift by 16.

Reproduction:

- [variance.test L19-L20, L44, L52-L53](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/arithmetic/variance.test#L19-L53), [std_dev.test L19-L20, L44-L45, L52-L53](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/arithmetic/std_dev.test#L19-L53), [multiply.test L16](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/arithmetic/multiply.test#L16), [shift_left.test L8](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/arithmetic/shift_left.test#L8). DuckDB 2.0.0: `SELECT var_samp(x), var_pop(x) FROM (VALUES (0.0), (100.0), (50.0), (25.0), (75.0)) t(x)` gives `(1562.5, 1250.0)`; `SELECT var_samp(x) FROM (VALUES (-5.0), (-3.0), (-1.0), (1.0), (3.0), (5.0)) t(x)` gives `14.0`. sverify's model gives the same.

How sverify handles it:

- The cases are triaged `case` in `upstream/substrait-cases.json`: they count as disagreements, and the replay fails only on a disagreement the ledger does not list.

Status: Still on main (ecb826b53abd, 2026-11-05): the two commits since a4d8e00342d0 touch the parsers and CI only. No upstream issue found.

See: issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`python/tools/sverify_dev/substrait_cases.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/substrait_cases.py), [`upstream/substrait-cases.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/substrait-cases.json).

Found by sverify_dev.substrait_cases, the replay of Substrait's function test cases against Profile.substrait (#444 step 4).

- Checked 2026-11-04 against substrait main@a4d8e00342d0, substrait-extensions 0.106.0: the cases are the same on main
- Checked 2026-11-07 against substrait main ecb826b53abd: triage: main compared; substrait-io/substrait searched


## ST-14: `logb`'s YAML defines `logb(x, b) => log_{b} (x)`: the value first, the base second


Project: Substrait 0.106.0 to main@a4d8e00342d0; status: confirmed; kind: bug.


`logb`'s YAML defines `logb(x, b) => log_{b} (x)`: the value first, the base second. Four of its test cases read the base first: `logb(10::i64, 100000::i64) = 5.0`, `logb(2::fp64, 7::fp64) = 2.8073549220576041` (log₂ 7), `logb(7::fp64, 1.0::fp64) = 0` (log₇ 1) and `logb(2.34::fp64, inf::fp64) = inf`. By the YAML they are log₁₀₀₀₀₀ 10 = 0.2, log₇ 2 ≈ 0.356, log₁ 7 (a division by zero) and log\_∞ 2.34 = 0. The cases further down the file (`logb(10::fp64, -inf::fp64)`, `logb(2.0::fp64, 0.0::fp64)`) also put the value second.

Reproduction:

- [logb.test L5-L10](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/logarithmic/logb.test#L5-L10); [functions_logarithmic.yaml L152-L164](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/extensions/functions_logarithmic.yaml#L152-L164) names the arguments `x` and `base`, in that order.

How sverify handles it:

- sverify reads `logb` as the YAML defines it. The four cases are triaged `case` in `upstream/substrait-cases.json`.

Status: Still on main (ecb826b53abd, 2026-11-05): the two commits since a4d8e00342d0 touch the parsers and CI only. No upstream issue found.

See: issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`python/tools/sverify_dev/substrait_cases.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/substrait_cases.py), [`upstream/substrait-cases.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/substrait-cases.json).

Found by sverify_dev.substrait_cases, the replay of Substrait's function test cases against Profile.substrait (#444 step 4).

- Checked 2026-11-04 against substrait main@a4d8e00342d0, substrait-extensions 0.106.0: the cases are the same on main
- Checked 2026-11-07 against substrait main ecb826b53abd: triage: main compared; substrait-io/substrait searched


## ST-15: Forty-five test cases state an option their function's YAML does not have, or a value the option does not list


Project: Substrait 0.106.0 to main@a4d8e00342d0; status: confirmed; kind: bug.


Forty-five test cases state an option their function's YAML does not have, or a value the option does not list. `lookaround:TRUE` (`regexp_count_substring`, `regexp_match_substring`, `regexp_replace`, `regexp_string_split`, 28 cases), `spaces_only:FALSE` (`ltrim`, `rtrim`, [trim](../reference/sql.Dialect.md#sverify.sql.Dialect.trim), 9 cases, three written `False`) and `full_unicode:TRUE` ([upper](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.upper), [lower](../reference/types.ColumnFacts.md#sverify.types.ColumnFacts.lower), 2 cases) are options of no YAML. `on_domain_error:NONE` (`ln`, `log10`, `log2`, `logb`, `acosh`, 5 cases) is not a value of `on_domain_error` (`NAN`, `NULL`, [ERROR](../reference/cli.ExitCode.md#sverify.cli.ExitCode.ERROR); `acosh` has `NAN`, [ERROR](../reference/cli.ExitCode.md#sverify.cli.ExitCode.ERROR)), and `on_division_by_zero:NAN` on `divide` of `i8` is not one of `NULL`, [ERROR](../reference/cli.ExitCode.md#sverify.cli.ExitCode.ERROR). The README says a case runs only on dialects that support its options, so a consumer can run none of these. Close by: `ln(0.0::fp64) [on_log_zero:NAN]` and its three siblings expect `null`, where `NAN` names a NaN.

Reproduction:

- For example [regexp_replace.test](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/string/regexp_replace.test), [trim.test](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/string/trim.test), [upper.test](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/string/upper.test), [ln.test L12, L17](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/logarithmic/ln.test#L12-L17), [acosh.test L12](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/arithmetic/acosh.test#L12), [divide.test L11](https://github.com/substrait-io/substrait/blob/b5aeda418813f657011bb82dd1300f996525c3ae/tests/cases/arithmetic/divide.test#L11). `python -m sverify_dev.substrait_cases` lists every case.

How sverify handles it:

- The replay checks each case's options against the YAML impl its arguments select before it runs the case; a case with an option or a value the YAML does not list is a disagreement triaged `case` in `upstream/substrait-cases.json`.

Status: Still on main (ecb826b53abd, 2026-11-05): the two commits since a4d8e00342d0 touch the parsers and CI only. No upstream issue found.

See: issues [\#444](https://github.com/AlexanderNenninger/substrait-lean/issues/444); files [`python/tools/sverify_dev/substrait_cases.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/substrait_cases.py), [`upstream/substrait-cases.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/upstream/substrait-cases.json).

Found by sverify_dev.substrait_cases, the replay of Substrait's function test cases against Profile.substrait (#444 step 4).

- Checked 2026-11-04 against substrait main@a4d8e00342d0, substrait-extensions 0.106.0: the cases are the same on main
- Checked 2026-11-07 against substrait main ecb826b53abd: triage: main compared; substrait-io/substrait searched


## ST-19: `substrait-validator` reports a `precision_time` or `precision_timestamp` literal with an error, \`not yet …


Project: Substrait substrait-validator main@157c13913ac2 (Substrait 0.88.1); status: duplicate; kind: bug.


`substrait-validator` reports a `precision_time` or `precision_timestamp` literal with an error, `not yet implemented: PrecisionTimestamp literals are not yet implemented` (code 0001), so a plan with a time or timestamp constant is never valid to it. The types themselves get a warning only. Substrait has used the precision temporal types since the plain `time` and `timestamp` were deprecated, so every plan with a timestamp constant meets it.

Reproduction:

- Export a plan that compares a timestamp column with a constant (the coverage case `time/compare with literal`: `t.filter(t.ts > ibis.timestamp("2024-01-01 00:00:00"))`) and validate it: `python -m sverify_dev.substrait_validator --only "compare with literal"`.

How sverify handles it:

- Recorded in `python/tests/substrait_validator.json`: the plans with such literals are `disagree` with this record, and the gate (`sverify_dev.substrait_validator --check`) passes on them.

Status: substrait-io/substrait-validator#608 (open) asks to implement the precision temporal types; the validator reports their literals as not implemented, at error level.

See: issues [\#862](https://github.com/AlexanderNenninger/substrait-lean/issues/862); upstream <https://github.com/substrait-io/substrait-validator/issues/608>; files [`python/tools/sverify_dev/substrait_validator.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tools/sverify_dev/substrait_validator.py), [`python/tests/substrait_validator.json`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/substrait_validator.json).

Found by sverify_dev.substrait_validator, the validation of every plan to_substrait exports (#862).

- Checked 2026-11-20 against substrait-validator main@157c13913ac2: rs/src/parse/expressions/literals.rs still reports both literals as not implemented; \#608 open


# delta-rs


## DL-1: `DeltaTable.history()` and `DeltaTable.alter.set_table_properties()` keep the GIL during object store requests


Project: delta-rs 1.6.6; status: filed.


`DeltaTable.history()` and `DeltaTable.alter.set_table_properties()` keep the GIL during object store requests. A server in the same Python process, such as moto's `ThreadedMotoServer`, never answers, and the call hangs. `optimize.compact`, `vacuum`, `create_checkpoint`, `merge` and `write_deltalake` release it and finish.

Reproduction:

- Start `moto.server.ThreadedMotoServer(port=5066)`, write a table to `s3://lake/t` with `AWS_ENDPOINT_URL=http://127.0.0.1:5066`, then call `DeltaTable(uri, storage_options=...).history()`: it never returns.

How sverify handles it:

- Test against moto in another process (`moto_server`). [DeltaSink](../reference/io.DeltaSink.md#sverify.io.DeltaSink) reads the history for its contract, so it hangs the same way in-process. This was the compaction "hang" of the homelab example: its maintenance set table properties first (#377).

Status: Reproduces on 1.6.6. `history()`: fixed on main by [\#4797](https://github.com/delta-io/delta-rs/pull/4797) (merged 2026-10-06), not released (latest python-v1.6.6, 2026-09-24). `set_table_properties()`: [\#4978](https://github.com/delta-io/delta-rs/issues/4978) open, fix [\#5005](https://github.com/delta-io/delta-rs/pull/5005) open, review required.

See: issues [\#377](https://github.com/AlexanderNenninger/substrait-lean/issues/377); upstream <https://github.com/delta-io/delta-rs/pull/4797>, <https://github.com/delta-io/delta-rs/issues/4978>, <https://github.com/delta-io/delta-rs/pull/5005>; files [`python/pyproject.toml`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/pyproject.toml), [`python/tests/test_io_delta_s3.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_io_delta_s3.py).

Found by \#377.

- Checked 2026-11-03 against deltalake 1.6.6: against the latest releases
- Checked 2026-11-04 against deltalake 1.6.6, moto 5.2.5, pyarrow 26.0.1: latest release; main read at dc415dc0a0, not built


## DL-2: `DeltaTable.history()` on a table loaded at an older version (`load_as_version`) lists the latest commits, …


Project: delta-rs 1.6.6; status: confirmed.


`DeltaTable.history()` on a table loaded at an older version (`load_as_version`) lists the latest commits, numbered as if the loaded version were the latest: after two commits, a table loaded at version 0 gives `[(0, 'WRITE'), (-1, 'WRITE')]`, where the commits are versions 1 and 0.

Reproduction:

- `write_deltalake(d, pa.table({'a': [1]}))`, `write_deltalake(d, pa.table({'a': [2]}), mode='append')`, `dt = DeltaTable(d); dt.load_as_version(0)`, then `[(c['version'], c['operation']) for c in dt.history(8)]` gives `[(0, 'WRITE'), (-1, 'WRITE')]`.

How sverify handles it:

- `DeltaSource.contract(version)` reads the latest table's history and keeps the commits up to `version` (`_last_contract`), where it loaded the table at `version` before and so returned the latest contract.

Status: Reproduces on 1.6.6, the latest release. On main (ca279b73, 2026-11-07) `history()` still numbers the commits down from the loaded snapshot's version while the log listing includes newer commits, read in the source (python/src/lib.rs, python/deltalake/table.py). No upstream issue found.

See: files [`python/src/sverify/io/delta.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/io/delta.py), [`python/tests/test_api_1_0_io.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_api_1_0_io.py).

Found by the API review's sweep (E2), tests/test_api_1_0_io.py.

- Checked 2026-11-05 against deltalake 1.6.6: latest release
- Checked 2026-11-07 against deltalake 1.6.6, delta-rs main ca279b73: triage: repro run on 1.6.6; main read; delta-io/delta-rs searched


## DL-3: With `delta.columnMapping.mode` set to [name](../reference/io.Secret.md#sverify.io.Secret.name) or `id`, the files hold columns under their physical names …


Project: delta-rs 1.6.6; status: confirmed.


With `delta.columnMapping.mode` set to [name](../reference/io.Secret.md#sverify.io.Secret.name) or `id`, the files hold columns under their physical names (`col-<uuid>`). delta-rs's PyArrow readers (`to_pyarrow_table`, `to_pyarrow_dataset`) look the files' columns up by logical name, find none, and return NULL for every non-partition column without an error. `QueryBuilder().register(...).execute(...)` reads the same table correctly.

Reproduction:

- ``` python
  import pyarrow as pa, tempfile
  from deltalake import DeltaTable, QueryBuilder, write_deltalake

  d = tempfile.mkdtemp()
  write_deltalake(d, pa.table({"id": [1, 2, 3]}), configuration={"delta.columnMapping.mode": "name"})
  dt = DeltaTable(d)
  print(dt.to_pyarrow_table()["id"].to_pylist())    # [None, None, None]
  print(dt.to_pyarrow_dataset().to_table()["id"].to_pylist())  # [None, None, None]
  print(pa.table(QueryBuilder().register("t", dt).execute("select id from t").read_all())["id"].to_pylist())  # [1, 2, 3]
  ```

How sverify handles it:

- [DeltaSource](../reference/io.DeltaSource.md#sverify.io.DeltaSource) reads a column-mapped table through `QueryBuilder` (delta-rs's own reader inside the `deltalake` package, as it already does for deletion vectors), whole and not by file, and reads the file statistics by physical name. The native scan reads the files by physical name or field id. Tests: `test_a_column_mapped_table_reads_its_values_and_its_renames` and the mapped property in `python/tests/test_io_native.py`.

Status: Reproduces on 1.6.6, the latest release. No upstream issue found (searched delta-io/delta-rs for column mapping, pyarrow NULL and physical name on 2026-11-18); \#4944 is about the protocol losing `columnMapping` after enabling a table feature, a different path. The DataFusion-based reader (`QueryBuilder`) returns the values.

See: issues [\#173](https://github.com/AlexanderNenninger/substrait-lean/issues/173); files [`python/src/sverify/io/delta.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/src/sverify/io/delta.py), [`python/tests/test_io_native.py`](https://github.com/AlexanderNenninger/substrait-lean/blob/main/python/tests/test_io_native.py).

Found by \#173.

- Checked 2026-11-18 against deltalake 1.6.6, pyarrow 26.0.1: latest release; macOS arm64
