### Breaking: 0.9's renamed names raise Python's own errors

0.10 kept 0.9.0's hints for one release, and they are now gone. A public name
0.9.0 renamed (`sverify.types.Observation`), the removed flags `--json` and
`--output-format`, and a sink that sets `_keeps_retired` now raise Python's own
`AttributeError`, argument error or nothing at all, without naming the
replacement. [Upgrading](upgrading.md#from-08-to-09) lists each replacement
([#3390](https://github.com/AlexanderNenninger/sverify/issues/3390)).
