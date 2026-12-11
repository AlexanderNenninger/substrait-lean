### The JSON schemas are served on the docs site

The docs site serves the schemas of the OpenLineage contract facet, the
refresh report, the quarantine table, the command line's output and the
report at `schemas/<name>/<format>.json`, for every format each one reads
([#3330](https://github.com/AlexanderNenninger/sverify/issues/3330)). The
`$id`s and the facet's `_schemaURL` stay as they were.
