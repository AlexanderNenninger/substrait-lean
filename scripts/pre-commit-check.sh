#!/usr/bin/env bash
# The `sverify-check` pre-commit hook (.pre-commit-hooks.yaml, #770 item 2):
# `sverify check` on each file pre-commit passes, exiting with the worst code
# of them (the greatest, as the check action does). Arguments that are not
# files, such as `--timeout 60` from the hook's `args`, go to each call.
#
# Once `sverify check` takes several targets (#2772) and skips a .py with no
# transform among them (#2773), this script goes: the hook's entry becomes
# `sverify check`, with `types: [python]`.
set -u
if ! command -v sverify > /dev/null; then
  echo "sverify-check: no sverify here; install it where pre-commit runs (pip install sverify)" >&2
  exit 2
fi
flags=()
files=()
for arg in "$@"; do
  if [ -f "$arg" ]; then files+=("$arg"); else flags+=("$arg"); fi
done
# `${a[@]+"${a[@]}"}` expands an empty array under `set -u` in macOS's bash 3.2 too.
code=0
for file in ${files[@]+"${files[@]}"}; do
  sverify check ${flags[@]+"${flags[@]}"} "$file"
  status=$?
  if [ "$status" -gt "$code" ]; then code=$status; fi
done
exit "$code"
