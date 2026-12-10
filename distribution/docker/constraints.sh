#!/usr/bin/env bash
# The image's dependency versions (distribution/docker/Dockerfile): uv.lock's, for
# the extras the image installs, written to distribution/docker/wheels/constraints.txt.
# Run from the repository's root. Left out: sverify and its engines (the `-e`
# lines; they come from wheels or PyPI at VERSION).
set -euo pipefail
uv export --frozen --no-hashes --no-dev --project python \
  --extra delta --extra iceberg --extra duckdb \
  | grep -v '^-e ' \
  > distribution/docker/wheels/constraints.txt
