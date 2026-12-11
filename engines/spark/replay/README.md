# Spark's golden files, replayed

The ledgers of `python -m sverify_dev.spark_replay` (#2615): one per golden file of
Spark's SQL tests at `v4.3.0`, and [control.json](control.json), which records each
query whose golden output sverify's own Spark session reproduces. The facts README
explains the replay ([../facts/README.md](../facts/README.md#sparks-tests)).

The ledgers hold each query's line, a hash of its text, its outcome and a normalized
reason, and no query text or data of Spark's tests. Spark's licence is
[LICENSE-spark](LICENSE-spark) (Apache-2.0).

CI judges every file against the ledgers with no JVM (the `evidence` job, under a
minute), and fails on a query that agreed and no longer does, or a new
disagreement, as the DuckDB replay does. It checks a sample of `control.json` on
Spark (`test (spark 1/2)`), which warns and never fails. After a change to the
lift, rewrite the ledgers with it (`--write`), and `--control` is needed only for a
new Spark release.
