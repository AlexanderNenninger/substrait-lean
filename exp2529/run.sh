#!/usr/bin/env bash
# Time each variant of the template tactic on a few generated entries (#2529).
set -uo pipefail
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
out="$HOME/results/keen-2529b/exp-$(git rev-parse --short HEAD)"; mkdir -p "$out"
lake build Sverify.DuckDB.LoweringOn.Table Sverify.Spark.LoweringOn.Table 2>&1 | tail -2
for f in exp2529/*.lean; do
  /usr/bin/time -f "%e %U %M" lake lean "$f" -- -M 8192 > "$out/$(basename $f).log" 2> "$out/$(basename $f).time"
  echo -e "$(basename $f)\t$(tail -1 "$out/$(basename $f).time")\t$(grep -c error "$out/$(basename $f).log")" | tee -a "$out/summary.tsv"
done
