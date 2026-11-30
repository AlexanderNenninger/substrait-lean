#!/usr/bin/env bash
# The image's dependency versions (distribution/docker/Dockerfile): uv.lock's, for
# the extras the image installs, written to distribution/docker/wheels/constraints.txt.
# Run from the repository's root. Left out: sverify and its engines (the `-e`
# lines; they come from wheels or PyPI at VERSION), and every package that
# `[tool.uv] override-dependencies` overrides. The lock follows an override
# that a wheel's own metadata does not (sqlglot for fakesnow), so pinning it
# would contradict the wheel.
set -euo pipefail
overrides=$(uv run --no-project --python 3.12 python - <<'PY'
import re
import tomllib

with open("pyproject.toml", "rb") as f:
    names = tomllib.load(f)["tool"]["uv"].get("override-dependencies", [])
print("|".join(re.escape(re.split(r"[\s\[~=<>!;]", n)[0]) for n in names))
PY
)
uv export --frozen --no-hashes --no-dev --project python \
  --extra delta --extra iceberg --extra duckdb \
  | grep -v '^-e ' \
  | { if [ -n "$overrides" ]; then grep -Ev "^($overrides)=="; else cat; fi; } \
  > distribution/docker/wheels/constraints.txt
