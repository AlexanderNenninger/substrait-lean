# <picture><source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/AlexanderNenninger/sverify/main/python/assets/logo-dark.svg"><img src="https://raw.githubusercontent.com/AlexanderNenninger/sverify/main/python/assets/logo.svg" alt="" width="40" height="40"></picture> sverify-duckdb

Sverify-duckdb is a working prototype, and so is sverify, which it extends.
Their proofs and code still need a human audit before anyone relies on their
results.

DuckDB as an engine of [sverify](https://alexandernenninger.github.io/sverify/),
its default one: a plan sverify proved is written as DuckDB SQL through a
lowering whose entries are proved against a model of DuckDB's functions
(the writer is tested,
[what a proved run covers](../../docs/trusted-base.md#what-a-proved-engine-run-covers)), and runs on the process's DuckDB database.
`pip install sverify` installs it without DuckDB, to write DuckDB's SQL for
`verify`; `pip install 'sverify[duckdb]'` adds DuckDB to run plans
(`sverify-duckdb[run]`). Sverify finds it
through its `ProfilePlugin` in the entry-point group `sverify.profiles`.

The directory is one engine package of #1189:

- `src/sverify_duckdb/`: the plugin (`PLUGIN`) with the table store
  (`DuckDBStore`), the dialect (`dialect`: `DUCKDB`) and the runner (`engine`);
- `facts/`: what DuckDB does at each of the core's options, the evidence for
  `Profile.duckdb` ([DuckDB's characterization](facts/README.md));
- `replay/`: the replay of DuckDB's sqllogictests, one ledger per area, the
  fuzz findings and the probes the facts cite;
- `tests/`: its tests, which run in sverify's test session
  (`python/pyproject.toml`'s `testpaths`);
- `Sverify/DuckDB/` and `lakefile.toml`: its Lean half, the Lake package
  `sverify-duckdb`: `Profile.duckdb` and the SQL printer's model, the black
  boxes, the choice table, the lowering (its generated entries and the
  lemmas they compute with) and `Engine.duckdb`, on the core, the analysis
  and engines-common alone, and the SQL lift (`Lift/`) with its generated
  entries ([the proof map](../../docs/proofs.md)).
