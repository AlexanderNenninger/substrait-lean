### Polars keeps a struct's field names

A struct column run on Polars kept its values but came back with fields named
`f0`, `f1`, … in place of the names the plan declares; nested structs were
refused. Polars now returns each struct, nested ones and those inside lists,
with its plan's field names, as the other engines do
([#2646](https://github.com/AlexanderNenninger/substrait-lean/issues/2646)). A
plan's `baseSchema` now also names the fields of a struct inside a list or
map, as Substrait's `NamedStruct` does.
