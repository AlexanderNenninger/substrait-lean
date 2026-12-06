"""The upstream test trees the dev tools read (DuckDB's, Polars's, Spark's,
Substrait's and SQLGlot's tests): one sparse, shallow, blobless clone each,
at a tag, kept in a cache."""

from __future__ import annotations

import subprocess
from pathlib import Path

_GIT = ("git", "-c", "advice.detachedHead=false")


def sparse_clone(url: str, tag: str, root: Path, *paths: str) -> None:
    """Clone `url` at `tag` into `root`, with only `paths` checked out."""
    root.parent.mkdir(parents=True, exist_ok=True)
    clone = ("clone", "-q", "--depth", "1", "--branch", tag, "--filter=blob:none", "--sparse")
    subprocess.run([*_GIT, *clone, url, str(root)], check=True)
    subprocess.run([*_GIT, "-C", str(root), "sparse-checkout", "set", *paths], check=True)


def head(root: Path) -> str | None:
    """The commit `root` is at, or None when it is no clone or git is missing."""
    try:
        r = subprocess.run(
            [*_GIT, "-C", str(root), "rev-parse", "HEAD"], capture_output=True, text=True
        )
    except OSError:
        return None
    return r.stdout.strip() if r.returncode == 0 else None
