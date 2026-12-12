## types.Rewrites


What the checker rewrote in the plan, and whether a run took the rewrite:


Usage

``` python
types.Rewrites(
    rules,
    gate,
    runs,
)
```


[Report.rewrites](Report.rewrites.md#sverify.Report.rewrites).

The rewrite rests on the preconditions ([requires](ContractedTransform.md#sverify.ContractedTransform.requires)), so a run takes it only where it checked them on its data (`docs/optimizations.md`, "The gate").


## Parameter Attributes


`rules: tuple[str, …]`  
The rules the checker applied, by id such as `"distinct_key"`, in the order it first applied them. Empty where it rewrote nothing.

`gate: str | None`  
Why the plan stays as written where the checker gave no rewrite to run (`"no_rewrite"`, `"profile"`, `"rows"`, `"issues"`, `"guard_free"`, `"near"`, `"closed"`, `"reads"` or `"functions"`), or None where it gave one.

`runs: Mapping[str, str]`  
Per engine, or `"to_sql"`, why its last run took the plan as written where the checker gave a rewrite: `"route"` (a route that does not rest on this report), `"unchecked"` (the run did not check the preconditions on its data), `"optimize"` (`run(optimize=False)`) or `"writer"` (the engine's writer refused the rewrite). An engine not in [runs](types.Rewrites.md#sverify.types.Rewrites.runs) took the rewrite.
