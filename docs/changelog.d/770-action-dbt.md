### The check action takes a dbt project

A target of `distribution/github-action` that is a dbt project's directory is compiled and checked by sverify-dbt: its findings join the SARIF uploaded to code scanning, and the job summary lists the proved tests that `dbt build --exclude selector:sverify_proved` skips. New inputs `dbt-adapter`, `dbt-profiles-dir` and `selectors`, and outputs `proved-tests` and `selectors-file` ([how-to](docs/how-to-command-line.md#in-github-actions), [#770](https://github.com/AlexanderNenninger/substrait-lean/issues/770)).

Fixes:

- The action's merged SARIF pointed a result's `ruleIndex` at its own log's rules; it points into the merged list now.
