# syntax=docker/dockerfile:1
# The sverify container image (#770 item 4): sverify with DuckDB, Delta Lake
# and Iceberg on a slim Python, for CI and for refreshes run as in-cloud jobs
# (docs/templates/pipelines/scripts/cloud-job.sh). The wheel bundles the checker,
# so the image adds nothing to the release.
#
#   docker build --build-arg VERSION=0.9.0 --tag sverify distribution/docker
#
# pip takes wheels in distribution/docker/wheels/ before PyPI, and with
# distribution/docker/wheels/constraints.txt (uv.lock's versions, from
# distribution/docker/constraints.sh) installs the dependencies the repository tests. The Wheels workflow's
# `image` job builds the image so from its own wheels and smoke-tests it, and
# pushes nothing. The registry and the name are the maintainer's (#770).
#
# python:3.12-slim, pinned by its multi-platform index digest (linux/amd64
# and linux/arm64 among them), as the workflows pin actions.
FROM python:3.12-slim@sha256:5b5fe805d367f8f5a359ded6ab2652b7f9a206453ee6ee789c0045ba6ec15016
ARG VERSION
RUN --mount=type=bind,source=wheels,target=/wheels \
    test -n "$VERSION" || { echo "set --build-arg VERSION" >&2; exit 1; }; \
    constraints=""; \
    if [ -f /wheels/constraints.txt ]; then constraints="--constraint /wheels/constraints.txt"; fi; \
    pip install --no-cache-dir --disable-pip-version-check --find-links /wheels $constraints \
      "sverify[delta,iceberg,duckdb]==$VERSION" \
    && useradd --create-home --uid 1000 sverify
ENV PYTHONUNBUFFERED=1
USER sverify
WORKDIR /work
CMD ["sverify", "--help"]
