### The engine facts' schema and checklist live in `engines/`

`characterization/` is gone. Its files moved beside the engine packages whose facts they describe: `engines/README.md` (how facts are judged), `engines/fact.schema.json`, `engines/areas.json` and `engines/case-differences.json`, and the DuckDB replay's baseline to `engines/duckdb/replay/benchmarks.json`. The schema's `$id` is now `https://github.com/AlexanderNenninger/substrait-lean/engines/fact.schema.json`; a fact document elsewhere that names the old `$id` or path updates it.
