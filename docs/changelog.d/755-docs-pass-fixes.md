### The pipelines template installs DuckDB, and keeps its Substrait plans

The pipelines template's `requirements.txt` now installs `sverify[delta,duckdb]`:
with `sverify[delta]` alone, its `refresh` and its own tests stopped at "no
engine that runs plans is installed". Its `check` workflow uploads the
Substrait plan of each node as the `substrait-plans` artifact, which the run
wrote and then dropped
([#755](https://github.com/AlexanderNenninger/sverify/issues/755)).
