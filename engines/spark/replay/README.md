# Spark's golden files, replayed

The ledgers of `python -m sverify_dev.spark_replay` (#2615): one per golden file of
Spark's SQL tests at `v4.3.0`, and [control.json](control.json), which records each
query whose golden output sverify's own Spark session reproduces. The facts README
explains the replay ([../facts/README.md](../facts/README.md#sparks-tests)).

The ledgers hold each query's line, a hash of its text, its outcome and a normalized
reason, and no query text or data of Spark's tests. Spark's licence is
[LICENSE-spark](LICENSE-spark) (Apache-2.0).

CI judges a sample of the files against the ledgers with no JVM (the `evidence`
job), and checks a sample of `control.json` on Spark (`test (spark 1/2)`). Both
warn and never fail. The full replay, `--write`, is a homelab run of about 13
minutes. After a change to the lift, the lean side is rewritten with it, and
`--control` is needed only for a new Spark release.
