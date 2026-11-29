"""The checker process across a fork and a rebuild in place (#2732): a
forked child starts its own `substrait-check --serve` and leaves its
parent's alone, and a checker rebuilt in place gets a new process and a
fresh memo."""

from __future__ import annotations

import json
import os
import stat
import sys
from collections.abc import Iterator
from pathlib import Path

import pytest

from sverify import _checker
from sverify._checker import _CHECKER, PROTOCOL, run_checker

# A `--serve` stand-in that answers each request with its own pid and its
# build's tag, and `--build` with the tag.
FAKE = f"""#!{sys.executable}
import os, sys
if sys.argv[1:] == ["--version"]:
    print("substrait-check protocol {PROTOCOL}")
    sys.exit(0)
if sys.argv[1:] == ["--build"]:
    print("generated proofs TAG")
    sys.exit(0)
while line := sys.stdin.buffer.readline():
    flag, n = line.split()
    sys.stdin.buffer.read(int(n))
    out = f"{{os.getpid()}} TAG".encode()
    sys.stdout.buffer.write(b"0 %d 0\\n" % len(out) + out)
    sys.stdout.buffer.flush()
"""


def _install(path: Path, tag: str) -> None:
    path.write_text(FAKE.replace("TAG", tag), encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IEXEC)


def _ask(stdin: str) -> tuple[int, str]:
    """The pid of the process that answered, and its build's tag."""
    pid, tag = run_checker(("--eval-spec",), stdin)[1].split()
    return int(pid), tag


@pytest.fixture
def fake(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Iterator[Path]:
    path = tmp_path / "substrait-check"
    _install(path, "checked")
    monkeypatch.setenv("SVERIFY_CHECKER", str(path))
    monkeypatch.setenv("SVERIFY_CACHE", "off")
    _CHECKER.close()
    _checker._run_checker.cache_clear()
    yield path
    _CHECKER.close()
    _checker._run_checker.cache_clear()


@pytest.mark.skipif(not hasattr(os, "fork"), reason="no fork here")
# The watchdog thread of an earlier test may be running.
@pytest.mark.filterwarnings("ignore:This process .* is multi-threaded:DeprecationWarning")
def test_a_forked_child_starts_its_own_process(fake: Path) -> None:
    parent, _ = _ask("a")
    proc = _CHECKER.proc
    assert proc is not None and proc.pid == parent
    r, w = os.pipe()
    child = os.fork()
    if child == 0:
        os.close(r)
        try:
            seen = {"proc": _CHECKER.proc is None, "answer": _ask("a")}
            _CHECKER.close()  # what the child's atexit does
        except BaseException as e:  # report it to the parent; the child never returns
            seen = {"error": repr(e)}
        os.write(w, json.dumps(seen).encode())
        os._exit(0)
    os.close(w)
    with os.fdopen(r, encoding="utf-8") as f:
        seen = json.loads(f.read())
    os.waitpid(child, 0)
    assert "error" not in seen, seen["error"]
    # The child forgot the parent's process and memo, and asked a process of its own.
    assert seen["proc"]
    assert seen["answer"][0] != parent
    # The parent's process lived through the child's exit and still answers it.
    assert _CHECKER.proc is proc and proc.poll() is None
    assert _ask("b") == (parent, "checked")


def test_a_rebuild_in_place_gets_a_new_process_and_memo(fake: Path) -> None:
    first, tag = _ask("a")
    assert tag == "checked"
    _rebuild(fake, "unchecked")
    second, tag = _ask("a")
    assert tag == "unchecked" and second != first


def test_a_rebuild_in_place_is_asked_for_its_build_again(fake: Path) -> None:
    _checker._generated_proofs.cache_clear()
    assert _checker.generated_proofs() is True
    _rebuild(fake, "unchecked")
    assert _checker.generated_proofs() is False


def _rebuild(path: Path, tag: str) -> None:
    """Rewrite the checker in place, with a later mtime."""
    _install(path, tag)
    st = path.stat()
    os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns + 1_000_000_000))
