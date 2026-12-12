### An engine's plugin in parts

An engine package's `ProfilePlugin` is made of the parts the engine brings
([#3396](https://github.com/AlexanderNenninger/sverify/issues/3396)), and
takes 11 fields in place of 33:

- a `Profile`: the checker, the probed versions, the settings, the
  translation and its shims, and the context facts;
- the `dialect` and the `sql` front-end, as before;
- a `Runtime` subclass: the engine's state store, whose class attributes are
  its runs, its settings reader and its version.

The functions the engine runs stay on the plugin. What a dialect writes for
the rows and the engine's own context functions are `Dialect.rows` and
`Dialect.context_native`. One engine has one record: a package's record
replaces a built-in one whole, and records of one engine are no longer merged
field by field. Where two installed packages register one engine, or an
engine's record does not load, sverify warns and refuses that engine's name
until one is uninstalled. `PLUGIN_API` is 8: engine packages need the same release.
