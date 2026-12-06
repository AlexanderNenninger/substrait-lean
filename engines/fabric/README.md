# The Fabric Warehouse

This folder is the start of the work on reading T-SQL as Microsoft Fabric's
Warehouse computes it ([#3016](https://github.com/AlexanderNenninger/substrait-lean/issues/3016)).
Its design is ruling F370 ([`docs/decisions/F370.json`](../../docs/decisions/F370.json)):
the T-SQL lift translates each construct into the core's operations at the
reference's options, with a fact behind it, or refuses it. The Warehouse adds
no core option and has no profile yet.

- [`facts/`](facts/): what the Warehouse does, as engine facts
  ([`fact.schema.json`](../fact.schema.json)). They cite Microsoft's
  documentation only. Each stays `open` until a run on Fabric confirms it, and
  no lift rule reads a construct before then (F370 C3). Gate #746 covers the
  engines with a Lean profile, so it leaves the Warehouse out
  (`sverify_dev.facts.gated`).
- [`census.json`](census.json): the constructs T-SQL items use, counted
  with SQLGlot's `tsql` reader by `sverify_dev.tsql_census`. The sources are
  Weaverstack's example project, a generated Weaverstack stress estate, and
  SQLGlot's own T-SQL tests at the pinned version. The census decides which
  facts and which lift slice come next.

To count again, for example after a SQLGlot upgrade:

```bash
cd python
uv run python -m sverify_dev.tsql_census --sqlglot \
  --source "weaverstack@86d6beb example=PATH/TO/weaverstack/examples/workspaces/Weaver Example" \
  --write
```

Fabric's probe results and recordings will live here once the maintainer has
settled whether Microsoft's terms allow publishing them.
