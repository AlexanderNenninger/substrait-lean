### Breaking: `Route.semantics` and `Meaning.semantics`

`sverify.types.Route.profile` and `sverify.types.Meaning.profile` are now
`semantics`, the one name of the public API for the profile a proof is under,
as in `verify(semantics=)`, `Report.semantics` and the report's JSON, whose
route key was already `semantics`. The old attributes raise `AttributeError`
([upgrading](upgrading.md#after-010),
[#3390](https://github.com/AlexanderNenninger/sverify/issues/3390)).
