### Shim texts come from the checker

What a shim does, as a route line says it, is written once in the shim's row
of the engine's Lean table (`ObsRow.shimmed "<key>" "<text>"`), and the
checker's verdict gives it beside the shim (`"text"`). A report's routes keep
it as `shim_texts`. Each engine's line now carries its own text, whichever
plugins are installed. `Profile.shim_text` is gone: an engine profile from
outside sverify gives its shims' texts in its Lean rows
([#3381](https://github.com/AlexanderNenninger/sverify/issues/3381)).
