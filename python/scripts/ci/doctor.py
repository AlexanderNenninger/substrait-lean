"""Check a development setup (`poe doctor`, docs/development.md).

Each line says ok, warn or FAIL, and what to do about a failure. A failure
stops `poe qa`; a warning only stops the tasks that need that piece (Java
for the Spark tests, a current checker for the tests that run sverify). The
script needs only the standard library, so it runs before python/.venv
exists:

    python3 python/scripts/ci/doctor.py
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
VENV = ROOT / "python" / ".venv"
#: What the tasks call from the venv (the root pyproject.toml).
VENV_TOOLS = ("poe", "ruff", "pyrefly", "pytest")
#: The Java versions Spark 4 runs on.
JAVA = (17, 21)
#: The files a checker build reads besides the Lean sources.
LEAN_INPUTS = ("lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain")


def run(*cmd: str) -> str | None:
    """The command's stdout and stderr, or None if it is missing or fails."""
    if shutil.which(cmd[0]) is None:
        return None
    try:
        done = subprocess.run(cmd, capture_output=True, text=True, timeout=60, cwd=ROOT)
    except (OSError, subprocess.SubprocessError):
        return None
    return (done.stdout + done.stderr).strip() if done.returncode == 0 else None


def toolchains(root: Path) -> dict[str, str]:
    """Each Lean package's `lean-toolchain`, by path relative to the root."""
    found = {}
    for path in sorted(root.glob("**/lean-toolchain")):
        if ".lake" in path.parts:
            continue
        found[str(path.relative_to(root))] = path.read_text(encoding="utf-8").strip()
    return found


def java_major(version_output: str) -> int | None:
    """The major version in `java -version`'s output: `1.8.0_402` is 8,
    `17.0.10` is 17."""
    m = re.search(r'version "(\d+)(?:\.(\d+))?', version_output)
    if m is None:
        return None
    major = int(m.group(1))
    return int(m.group(2) or 0) if major == 1 else major


def lean_inputs(root: Path) -> list[Path]:
    """The tracked files a checker build reads: Lean sources and Lake's files."""
    listed = run("git", "ls-files", "*.lean", *(f"*{name}" for name in LEAN_INPUTS))
    if listed is None:
        return [p for p in root.rglob("*.lean") if ".lake" not in p.parts]
    return [root / line for line in listed.splitlines() if line]


def newer_than(binary: Path, inputs: list[Path]) -> Path | None:
    """The newest input changed after the binary was built, if any."""
    built = binary.stat().st_mtime
    newest = max((p for p in inputs if p.exists()), key=lambda p: p.stat().st_mtime, default=None)
    if newest is not None and newest.stat().st_mtime > built:
        return newest
    return None


def checks() -> list[tuple[str, str, str]]:
    """(status, what, detail) for each piece of the setup."""
    out: list[tuple[str, str, str]] = []

    def ok(what: str, detail: str = "") -> None:
        out.append(("ok", what, detail))

    def warn(what: str, detail: str) -> None:
        out.append(("warn", what, detail))

    def fail(what: str, detail: str) -> None:
        out.append(("FAIL", what, detail))

    # Lean
    pins = toolchains(ROOT)
    wanted = pins.get("lean-toolchain", "")
    differ = sorted(path for path, pin in pins.items() if pin != wanted)
    if differ:
        fail("lean-toolchain", f"{', '.join(differ)} differ from the root's {wanted}")
    elan = run("elan", "--version")
    if elan is None:
        fail("elan", "missing: install it from https://github.com/leanprover/elan")
    else:
        ok("elan", elan.splitlines()[0])
        installed = run("elan", "toolchain", "list") or ""
        if wanted and wanted not in installed:
            warn("Lean", f"{wanted} is not installed yet; the first `lake build` installs it")
        else:
            ok("Lean", wanted)

    # Python
    uv = run("uv", "--version")
    if uv is None:
        fail("uv", "missing: install it from https://docs.astral.sh/uv/")
    else:
        ok("uv", uv)
    python = VENV / "bin" / "python"
    if not python.exists():
        fail("python/.venv", "missing: `uv sync --project python` (its build runs `lake build`)")
    else:
        version = run(str(python), "--version") or "unknown"
        missing = [t for t in VENV_TOOLS if not (VENV / "bin" / t).exists()]
        if missing:
            tools = ", ".join(missing)
            fail("python/.venv", f"{version}, without {tools}: `uv sync --project python`")
        else:
            ok("python/.venv", version)
        if run(str(python), "-c", "import sverify") is None:
            warn("sverify", "not installed in python/.venv: `uv sync --project python`")

    # Java, for Spark
    java = run("java", "-version")
    major = java_major(java) if java else None
    if major in JAVA:
        ok("Java", str(major))
    else:
        found = "missing" if java is None else f"Java {major}"
        warn("Java", f"{found}; the Spark tests need Java 17 or 21")

    # The checker
    env = os.environ.get("SVERIFY_CHECKER")
    binary = Path(env) if env else ROOT / ".lake" / "build" / "bin" / "substrait-check"
    if not binary.exists():
        warn("substrait-check", f"{binary} is missing: `poe build-checker`")
    elif env:
        ok("substrait-check", f"$SVERIFY_CHECKER: {binary}")
    elif (stale := newer_than(binary, lean_inputs(ROOT))) is not None:
        rel = stale.relative_to(ROOT)
        warn("substrait-check", f"older than {rel}: `poe build-checker`")
    else:
        ok("substrait-check", "newer than every Lean input")
    return out


def main() -> int:
    results = checks()
    for status, what, detail in results:
        print(f"{status:<5} {what:<16} {detail}".rstrip())
    return 1 if any(status == "FAIL" for status, _, _ in results) else 0


if __name__ == "__main__":
    sys.exit(main())
