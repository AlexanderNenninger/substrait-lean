### Preconditions written as functions are checked one by one

- A precondition written as a function shares its label with every other
  function of the same name: each lambda is `<lambda>`, and the closures of one
  factory share theirs. Where one of them held, from a table's metadata, from
  an earlier proof, from a view of the same pipeline or from an upstream
  transform's guarantee, the others were taken to hold too, and the data was
  never checked against them. A transform could then be proved on data that
  broke its preconditions. sverify now matches conditions by what they state:
  SQL by its text, an Ibis deferred or expression by its structure, and a
  function by its identity
  ([#3087](https://github.com/AlexanderNenninger/substrait-lean/issues/3087)).
- `sv.verify` and `sv.transform` refuse two different conditions with one
  label on one input, or in `ensures`, since a report could not tell them
  apart. Give each function a name of its own, or write the condition as an
  Ibis deferred or SQL.
