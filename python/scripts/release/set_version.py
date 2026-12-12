"""Set sverify's version in every place that carries it (#1606).

    python scripts/release/set_version.py 0.9.0.dev0
    python scripts/release/set_version.py --check [VERSION]

One release is one version, in several strings: the `version` of `python/`,
`dbt/` and each `engines/<engine>/pyproject.toml`, and the `==` pins that tie
them together (`sverify==` in `dbt/` and the engines, `sverify-<engine>[run]==`
in `python/` for the engines it has an extra of). The release bump and the step
that reopens main (a `.dev0` of the next minor, so a build from main is never
taken for a release) both run this; `uv.lock` and `python/README.md`'s links
follow as the release skill says. The Wheels workflow sets a nightly's
version (`0.10.0.dev42+gabc1234`) with it, and `--check` is its check that
every place carries one version (`VERSION`, else `python/`'s).
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
#: The engine packages sverify has an extra of.
ENGINES = ("duckdb", "polars", "spark")
#: The files, and the pins each holds besides its own `version`. The Fabric
#: Warehouse's package (#3016) has no extra of sverify's yet.
PINS = {
    "python/pyproject.toml": [rf'"sverify-{e}(\[[a-z]+\])?==' for e in ENGINES],
    "dbt/pyproject.toml": ['"sverify=='],
    # Polars's and Spark's stores take DuckDB's operations that group rows
    # (ruling 403, C-3): their `run` extras pin `sverify-duckdb[run]`.
    **{
        f"engines/{e}/pyproject.toml": [
            '"sverify==',
            *([r'"sverify-duckdb(\[[a-z]+\])?=='] if e in ("polars", "spark") else []),
        ]
        for e in (*ENGINES, "fabric")
    },
}
_VERSION = re.compile(
    r"[0-9]+(\.[0-9]+)*((a|b|rc)[0-9]+)?(\.dev[0-9]+)?(\+[a-z0-9]+(\.[a-z0-9]+)*)?"
)
_OWN = re.compile(r'(?m)^version = "([^"]*)"')


def rewrite(text: str, version: str, pins: list[str]) -> str:
    """`text` with its own version and `pins` at `version`."""
    text, n = re.subn(r'(?m)^(version = ")[^"]*(")', rf"\g<1>{version}\g<2>", text, count=1)
    if n != 1:
        raise ValueError("no version line")
    for pin in pins:
        text, n = re.subn(rf'({pin})[^"]*"', rf'\g<1>{version}"', text)
        if not n:
            raise ValueError(f"no pin {pin}")
    return text


def versions(root: Path = ROOT) -> dict[str, set[str]]:
    """Each file's own version and the versions of its pins."""
    found = {}
    for name, pins in PINS.items():
        text = (root / name).read_text(encoding="utf-8")
        own = _OWN.search(text)
        found[name] = {own[1]} if own else set()
        for pin in pins:
            pinned = {m["v"] for m in re.finditer(rf'{pin}(?P<v>[^"]*)"', text)}
            found[name] |= pinned or {f"no {pin}"}
    return found


def check(version: str | None = None, root: Path = ROOT) -> list[str]:
    """The files whose version or pins are not `version` (default: `python/`'s)."""
    if version is None:
        own = _OWN.search((root / "python" / "pyproject.toml").read_text(encoding="utf-8"))
        version = own[1] if own else "(none)"
    return [
        f"{name}: {', '.join(sorted(found - {version}))} where {version} was expected"
        for name, found in versions(root).items()
        if found != {version}
    ]


def set_version(version: str, root: Path = ROOT) -> None:
    if not _VERSION.fullmatch(version):
        sys.exit(f"not a version: {version!r}")
    for name, pins in PINS.items():
        path = root / name
        path.write_text(rewrite(path.read_text(), version, pins))


if __name__ == "__main__":
    if len(sys.argv) in (2, 3) and sys.argv[1] == "--check":
        problems = check(sys.argv[2] if len(sys.argv) == 3 else None)
        sys.exit("\n".join(problems) if problems else None)
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    set_version(sys.argv[1])
