# sverify check

A composite GitHub Action that runs one `sverify check --format sarif` on the targets with the
default 30 s timeout and uploads its SARIF run to code scanning. The job exits with the worst code
of the targets'. [Checking without running, and the command line](../../docs/how-to-command-line.md#in-github-actions)
has an example and the inputs.

## Versions

`version` is the sverify the action installs from PyPI. It defaults to the latest release; the
action and the package are tagged together at 1.0. The action needs sverify 0.10.0 or later, and
sverify-dbt at the same version for a dbt project. It checks the installed version first and fails
once, naming the minimum. Releases before 0.10.0 take the action at their own tag.

A dbt project's directory is compiled (`dbt deps`, then `dbt compile`) and checked by
`sverify-dbt check --format sarif --selectors`. Its findings join the SARIF run (sverify's merge)
with their paths from the repository's root, and the job summary lists the proved tests that
`dbt build --exclude selector:sverify_proved` skips. `require-proved` does not apply to it:
sverify-dbt fails a job on a contract that does not match.

`source` installs something else (a wheel or a checkout), for testing a build.
