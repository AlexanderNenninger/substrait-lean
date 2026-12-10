### sverify-dbt reads sources a macro names directly

A model that reads a source by its relation name rather than through `source()` (as Fivetran's `union_data` macro does) now has that relation's tests as preconditions, as if it had used `source()`. A name that no relation in the manifest has, such as a view a project's macro points at, is still refused ([#3170](https://github.com/AlexanderNenninger/substrait-lean/issues/3170)).
