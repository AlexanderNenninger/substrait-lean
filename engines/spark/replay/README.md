# Spark's golden files, replayed

The ledgers of `python -m sverify_dev.spark_replay` (#2615): one per golden file of
Spark's SQL tests at `v4.3.0`, and [control.json](control.json), which records each
query whose golden output sverify's own Spark session reproduces. The facts README
explains the replay ([../facts/README.md](../facts/README.md#sparks-tests)).

The ledgers hold each query's line, a hash of its text, its outcome and a normalized
reason, and no query text or data of Spark's tests. Spark's licence is
[LICENSE-spark](LICENSE-spark) (Apache-2.0).
