### A setting no longer lists its facts

`sverify.profiles.Setting` drops its `facts` field
([#3402](https://github.com/AlexanderNenninger/sverify/issues/3402)): each
fact's own `settings` field already names the settings it was probed under,
so the link is stated once, in the facts. An engine package builds a
`Setting` from its name, expected values, action, `affects` and `options`.
This is part of the same plugin API as the parts above, so `PLUGIN_API`
stays 8. The message for a setting that differs names the facts folder in
place of the first three ids: `duckdb's integer_division is True, and the
facts of semantics="duckdb" hold under False (the facts in
engines/duckdb/facts that name integer_division): …`.
