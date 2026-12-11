### Plugins name the engines whose Ibis backend gives each `now()` its own value

`ProfilePlugin.context_refused` names the engine fact saying the engine's Ibis
backend gives each `ibis.now()` and `ibis.today()` a value of its own, so the
context's one value would misstate the plan. Polars sets it, and `verify`
refuses them under its semantics or on its tables, citing the fact, as before
([#3239](https://github.com/AlexanderNenninger/substrait-lean/issues/3239)).
`ProfilePlugin.context_native` is the plugin's own functions for the context,
which `to_sql` binds (see above). `PLUGIN_API` is 7: engine packages need the
same release.
