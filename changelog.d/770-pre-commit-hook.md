### A pre-commit hook

`sverify-check` runs one `sverify check` on the pipeline files a commit changes, with the sverify installed where pre-commit runs ([how-to](docs/how-to-command-line.md#in-pre-commit), [#770](https://github.com/AlexanderNenninger/substrait-lean/issues/770)). It needs sverify 0.10.0 or later and pre-commit 4.4 or later.

### The check action needs sverify 0.10.0

`distribution/github-action` passes its targets to one `sverify check`, so it needs sverify 0.10.0 or later; with an older `version` it fails once, naming the minimum. Releases before 0.10.0 take the action at their own tag.
