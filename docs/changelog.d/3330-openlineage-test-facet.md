### OpenLineage runs carry the standard `test` facet

A refresh's COMPLETE or FAIL event carries OpenLineage's `test` run facet
beside `sverify_contract`: one test per postcondition, `pass` when proved,
`pass` or `fail` with the run when checked on the data, `skip` when neither
([how-to](how-to-openlineage.md#events),
[#3330](https://github.com/AlexanderNenninger/sverify/issues/3330)).
