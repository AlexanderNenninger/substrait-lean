### A missing engine raises `EngineMissingError`

A call that names an engine whose extra is not installed raises
`sverify.errors.EngineMissingError` (code `engine_missing`), with
`pip install 'sverify[<engine>]'` in its message. This covers running on the
engine, `verify` under its semantics, and now also `sverify.sql(...)` with
that engine's `semantics=` or `dialect=`, which raised `ValueError` before.
The error is an `ImportError` and a `SverifyError`, so handlers of the
`ImportError` `verify` and `connect` raised still catch it
([#3390](https://github.com/AlexanderNenninger/sverify/issues/3390)).
