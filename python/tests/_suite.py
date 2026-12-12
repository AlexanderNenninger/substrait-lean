"""Backends and example counts: the test suite's hooks and fixtures, as a
pytest plugin. `tests/conftest.py` and each engine package's
(`engines/<engine>/tests/conftest.py`) load it with `pytest_plugins`, so it
applies to every test of the run.

Every test runs under one backend, which is also a marker: `poe test-polars`
(`pytest -m polars`) runs the Polars tests, and CI runs one job per backend.
A test's backend is its `engine` parameter (or `sv_engine`, from sverify's
pytest plugin), else its `backend` mark (on the test or as the module's
`pytestmark`), else the engine whose folder it is in (`engines/<engine>/tests/`),
else `core`: Lean, the producers, and DuckDB as the oracle.
Tests comparing two engines with each other stay in `core`. The engine
tests run on every engine with a profile, Spark's too (`_engines.py`).

`tests/lift_backlog.json` lists the tests that wait on SQL the lift
(`sverify.sql_lift`) does not read yet: the backlog of M2 (#240), each with
the reason it waits (`python -m sverify_dev.bugs` checks it). A listed
test that fails because the lift refuses its SQL is an expected failure,
with the refusal as its reason (`pytest -rx`); one that fails otherwise
fails, and one that passes fails too, until its line is removed (strict). A
test that is not listed fails as usual, whatever refuses it.
`SVERIFY_LIFT_BACKLOG=<file> pytest …` writes the tests the lift refuses to
`<file>`, one node id per line, to start or prune the list.

Two profiles, chosen by `SVERIFY_PROFILE`: `dev` (the default, except in
CI) runs every Hypothesis test with a tenth of its examples (at least 3), for
a quick local loop; `ci` (the default when `CI` is set, and `poe test-all`)
keeps the full counts. `SVERIFY_EXAMPLES=0.25` sets the fraction itself.
Every `@settings` sets `max_examples` itself, so a Hypothesis profile would
not reach them; this scales the settings each test carries.

`slow` marks the tests `poe test` leaves out (`-m "not slow"`): the ones
that take seconds even in the `dev` profile (engine agreement on many
queries, long streams, replays), and every Spark test, which starts a JVM.
`poe test-all`, `poe qa` and CI run them.

`chaos` marks the crash-injection suite in `tests/chaos/` (`poe
test-chaos`). A run collects it only when its `-m` expression names
`chaos`, so `poe test`, `poe test-all` and CI leave it out.

`snapshot(path, text)` checks a test's output against the file at `path`;
`SVERIFY_UPDATE_SNAPSHOTS=1` writes it there first, so the run re-records
every snapshot it reaches (the SQL snapshots, the pipeline corpus's ledger).
Any other value, or none, compares.

`SVERIFY_SHARD=2/3` keeps the second of three shards of the selected tests
(CI splits `core` three ways and `spark` two); the shards together are the
whole run. `shards.json` (`core`) and `spark_shards.json` assign the tests CI
has timed, balanced by their durations (`sverify_dev.shard_durations`); the
others go by a hash of the node id.
"""

import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import uuid
from collections.abc import Callable
from pathlib import Path
from typing import Any

import pytest
from hypothesis import settings

from sverify.engines import ENGINES

#: Keep in step with the `test-*` poe tasks and the CI matrix.
BACKENDS = ("core", *ENGINES, "snowflake", "spark")

PROFILE = os.environ.get("SVERIFY_PROFILE") or ("ci" if os.environ.get("CI") else "dev")
if PROFILE not in ("dev", "ci"):
    raise ValueError(f"SVERIFY_PROFILE={PROFILE!r}: expected 'dev' or 'ci'")
SCALE = float(os.environ.get("SVERIFY_EXAMPLES") or ("1" if PROFILE == "ci" else "0.1"))


def pytest_configure(config: pytest.Config) -> None:
    # The checker's answers go to a cache of the run's own, which its xdist
    # workers share (they inherit the environment), never the user's.
    if not hasattr(config, "workerinput") and "SVERIFY_CACHE_DIR" not in os.environ:
        config._proof_cache = tempfile.mkdtemp(prefix="sverify-test-cache-")  # type: ignore[attr-defined]
        os.environ["SVERIFY_CACHE_DIR"] = config._proof_cache  # type: ignore[attr-defined]
    config.addinivalue_line("markers", "backend(name): the backend a test runs under")
    config.addinivalue_line("markers", "slow: left out of `poe test`, run by CI and `poe test-all`")
    config.addinivalue_line("markers", "chaos: crash injection, only run by `-m chaos`")
    config.addinivalue_line(
        "markers",
        "polars_uninspectable: its Polars plan is longer than Polars's plan formatter "
        "takes (PL-20), so the streaming check skips it: an exact double sum's limb state",
    )
    config._lift_refused = []  # type: ignore[attr-defined]
    for name in BACKENDS:
        config.addinivalue_line("markers", f"{name}: set from the test's backend")


def _lift_refusal(exc: BaseException | None) -> str | None:
    """The lift's refusal behind an exception (it, or what it was raised
    from), if that is what it is."""
    from sverify.plan_json import Unsupported

    seen: set[int] = set()
    while exc is not None and id(exc) not in seen:
        seen.add(id(exc))
        tb = exc.__traceback__
        while tb is not None:
            if (
                isinstance(exc, Unsupported)
                and os.path.join("sverify", "sql_lift", "") in tb.tb_frame.f_code.co_filename
            ):
                return str(exc).splitlines()[0]
            tb = tb.tb_next
        exc = exc.__cause__ or exc.__context__
    return None


#: The tests that wait on the lift (`tests/lift_backlog.json`), by node id.
BACKLOG = {
    entry["test"]
    for entry in json.loads((Path(__file__).parent / "lift_backlog.json").read_text())["tests"]
}


#: `python/`, which the backlog's node ids are relative to.
_PYTHON = Path(__file__).resolve().parents[1]


def backlog_id(item: pytest.Item) -> str:
    """`item`'s node id as `tests/lift_backlog.json` writes it: its file
    relative to `python/` (`../engines/spark/tests/…` for an engine
    package's), whatever rootdir and arguments the run has, so the session's
    own ids (`test_sql_spark.py::…` from `-m spark`) still match."""
    rel = os.path.relpath(item.path, _PYTHON).replace(os.sep, "/")
    return rel + item.nodeid[item.nodeid.index("::") :] if "::" in item.nodeid else rel


@pytest.hookimpl(hookwrapper=True)
def pytest_runtest_makereport(item: pytest.Item, call: pytest.CallInfo) -> Any:
    outcome = yield
    report = outcome.get_result()
    node = backlog_id(item)
    listed = node in BACKLOG
    if report.failed and call.excinfo is not None:
        reason = _lift_refusal(call.excinfo.value)
        if reason is None:
            return
        if os.environ.get("SVERIFY_LIFT_BACKLOG"):
            item.config._lift_refused.append(node)  # type: ignore[attr-defined]
        if listed:
            report.outcome = "skipped"
            report.wasxfail = f"#240, the lift refuses: {reason}"
    elif listed and call.when == "call" and report.passed:
        report.outcome = "failed"
        report.longrepr = (
            f"{node} passes: the lift reads its SQL now, so remove it from tests/lift_backlog.json"
        )


def pytest_unconfigure(config: pytest.Config) -> None:
    if cache := getattr(config, "_proof_cache", None):
        shutil.rmtree(cache, ignore_errors=True)


def pytest_sessionfinish(session: pytest.Session) -> None:
    if path := os.environ.get("SVERIFY_LIFT_BACKLOG"):
        refused = getattr(session.config, "_lift_refused", [])
        with open(path, "a", encoding="utf-8") as f:
            f.writelines(f"{n}\n" for n in refused)


def backend(item: pytest.Item) -> str:
    callspec = getattr(item, "callspec", None)
    for param in ("engine", "sv_engine"):  # `sv_engine`: sverify's pytest plugin
        if callspec is not None and param in callspec.params:
            return callspec.params[param]
    if mark := item.get_closest_marker("backend"):
        return mark.args[0]
    folders = (_FOLDERS.get(p) for p in Path(item.path).resolve().parents)
    return next((name for name in folders if name), "core")


#: Each engine package's test folder, `engines/<engine>/tests/`, and the backend
#: its tests run under, in subfolders too, unless they say otherwise.
_FOLDERS = {
    _PYTHON.parent / "engines" / name / "tests": name for name in BACKENDS if name != "core"
}


#: The shard tables, one per split: `core` three ways, `spark` two.
SHARDS = [Path(__file__).with_name(name) for name in ("shards.json", "spark_shards.json")]


def _shard_table(n: int) -> dict[str, int]:
    """The shard of each test, from the tables that split `n` ways."""
    found: dict[str, int] = {}
    for path in SHARDS:
        try:
            table = json.loads(path.read_text())
        except (OSError, ValueError):
            continue
        if table.get("n") == n:
            found |= table["shard"]
    return found


def _shard(config: pytest.Config, items: list[pytest.Item]) -> None:
    """Keep the shard `SVERIFY_SHARD` names (`i/n`, 1-based) of `items`."""
    spec = os.environ.get("SVERIFY_SHARD")
    if not spec:
        return
    i, n = map(int, spec.split("/"))
    if not 1 <= i <= n:
        raise pytest.UsageError(f"SVERIFY_SHARD={spec}: expected i/n with 1 <= i <= n")

    # The assignment `sverify_dev.shard_durations` balanced by CI's recorded
    # durations; a test it doesn't list goes by a hash of its node id.
    table = _shard_table(n)

    def shard(item: pytest.Item) -> int:
        if (i := table.get(item.nodeid)) is not None:
            return i
        return int(hashlib.sha256(item.nodeid.encode()).hexdigest(), 16) % n + 1

    keep = [item for item in items if shard(item) == i]
    config.hook.pytest_deselected(items=[item for item in items if shard(item) != i])
    items[:] = keep


def _leave_out_chaos(config: pytest.Config, items: list[pytest.Item]) -> None:
    """Deselect the chaos suite unless `-m` names it."""
    if "chaos" in (config.option.markexpr or ""):
        return
    chaos = [item for item in items if item.get_closest_marker("chaos")]
    if chaos:
        config.hook.pytest_deselected(items=chaos)
        items[:] = [item for item in items if not item.get_closest_marker("chaos")]


def pytest_collection_modifyitems(config: pytest.Config, items: list[pytest.Item]) -> None:
    _leave_out_chaos(config, items)
    for item in items:
        name = backend(item)
        if name not in BACKENDS:
            raise pytest.UsageError(f"{item.nodeid}: unknown backend {name!r}")
        item.add_marker(name)
        if name == "spark":
            item.add_marker("slow")
    _shard(config, items)
    if SCALE == 1:
        return
    # Parametrized items share one test function: scale each once.
    tests: dict[int, Any] = {}
    for item in items:
        test = getattr(item, "obj", None)
        if hasattr(test, "hypothesis"):
            tests[id(test)] = test
    for test in tests.values():
        given = test._hypothesis_internal_use_settings  # noqa: SLF001
        test._hypothesis_internal_use_settings = settings(  # noqa: SLF001
            given, max_examples=max(min(given.max_examples, 3), round(given.max_examples * SCALE))
        )


@pytest.fixture(autouse=True)
def _polars_plans_stream(monkeypatch: pytest.MonkeyPatch, request: pytest.FixtureRequest) -> None:
    """Every plan the tests run on Polars runs on the streaming engine with no
    node on the in-memory engine but those `ALLOWED_FALLBACKS` lists, each
    an operation Polars 2.2.0 cannot stream (#444). A new fallback fails the
    test that meets it, and so does a plan Polars cannot describe, except in
    a test marked `polars_uninspectable` (#2801)."""
    try:
        from sverify_polars import engine as polars_engine
    except ImportError:
        return
    collect = polars_engine.collect
    uninspectable = request.node.get_closest_marker("polars_uninspectable") is not None

    def checked(lf):
        try:
            found = polars_engine.disallowed_fallbacks(lf)
        except Exception:  # noqa: BLE001 - the plan's own error comes from `collect`
            found = []
        if uninspectable:
            found = [n for n in found if n != polars_engine.UNINSPECTABLE]
        if found:
            raise AssertionError(
                "the streaming plan runs these nodes on the in-memory engine, which "
                "polars_engine.ALLOWED_FALLBACKS does not allow:\n" + "\n".join(found)
            )
        return collect(lf)

    monkeypatch.setattr(polars_engine, "collect", checked)


def pytest_runtest_logstart(nodeid: str, location: tuple) -> None:
    """Write the test about to run to `$SVERIFY_FUZZ_PROGRESS.<worker>`, if
    set: the nightly fuzz run (`sverify_dev.fuzz_nightly`) names the test a
    batch was on when its watchdog stopped it."""
    if path := os.environ.get("SVERIFY_FUZZ_PROGRESS"):
        worker = os.environ.get("PYTEST_XDIST_WORKER", "main")
        Path(f"{path}.{worker}").write_text(json.dumps({"node": nodeid}), encoding="utf-8")


def pytest_runtest_logreport(report: pytest.TestReport) -> None:
    """Append each test phase's duration to `$SVERIFY_TEST_TIMINGS`, if set:
    what `sverify_dev.shard_durations` balances the shards by. Each xdist
    worker appends its own lines."""
    if path := os.environ.get("SVERIFY_TEST_TIMINGS"):
        with open(path, "a", encoding="utf-8") as f:
            f.write(json.dumps({"test": report.nodeid, "s": round(report.duration, 4)}) + "\n")


@pytest.fixture(scope="session")
def spark() -> Any:
    """The Spark session of the tests (`spark_session.session`): one JVM for the
    process; without pyspark or a JVM the test is skipped."""
    from spark_session import session

    return session()


#: `SVERIFY_UPDATE_SNAPSHOTS=1`: `snapshot` writes instead of only comparing.
UPDATE_SNAPSHOTS = os.environ.get("SVERIFY_UPDATE_SNAPSHOTS") == "1"


@pytest.fixture
def snapshot() -> Callable[[Path, str], None]:
    """Check `text` against the file at `path`, after writing it there under
    `SVERIFY_UPDATE_SNAPSHOTS=1`. As bytes: a `\\r` in the text stays one, where
    `read_text` reads it as `\\n`."""

    def check(path: Path, text: str) -> None:
        if UPDATE_SNAPSHOTS:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode())
        assert path.exists(), f"no snapshot {path.name}; SVERIFY_UPDATE_SNAPSHOTS=1 writes it"
        assert path.read_bytes().decode() == text, (
            f"{path.name} differs; SVERIFY_UPDATE_SNAPSHOTS=1 rewrites it"
        )

    return check


@pytest.fixture
def target(request: pytest.FixtureRequest, engine: str) -> Any:
    """What `run_plan` runs on for the test's `engine` parameter: the name, or
    for Spark the session."""
    return request.getfixturevalue("spark") if engine == "spark" else engine


# A moto S3 server and a bucket on it, for the tests that read or write an object
# store. The server runs in another process: delta-rs hangs against one in this
# process (`docs/upstream/bugs/DL-1.json`).
@pytest.fixture(scope="module")
def endpoint():
    pytest.importorskip("moto.server")
    with socket.socket() as s:
        s.bind(("127.0.0.1", 0))
        port = s.getsockname()[1]
    server = subprocess.Popen(
        [sys.executable, "-m", "moto.server", "-p", str(port)],
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    url = f"http://127.0.0.1:{port}"
    try:
        for _ in range(100):
            try:
                socket.create_connection(("127.0.0.1", port), timeout=0.1).close()
                break
            except OSError:
                time.sleep(0.1)
        else:
            pytest.fail("moto's server did not start")
        yield url
    finally:
        server.kill()
        server.wait()


@pytest.fixture
def lake(endpoint):
    """A new bucket, and the storage options to reach it."""
    from sverify.io import Storage

    boto3 = pytest.importorskip("boto3")
    bucket = f"lake-{uuid.uuid4().hex[:12]}"
    boto3.client(
        "s3",
        endpoint_url=endpoint,
        aws_access_key_id="test",
        aws_secret_access_key="test",
        region_name="us-east-1",
    ).create_bucket(Bucket=bucket)
    options = {
        "AWS_ENDPOINT_URL": endpoint,
        "AWS_ACCESS_KEY_ID": "test",
        "AWS_SECRET_ACCESS_KEY": "test",
        "AWS_REGION": "us-east-1",
        "AWS_ALLOW_HTTP": "true",
        "AWS_CONDITIONAL_PUT": "etag",
    }
    return f"s3://{bucket}", Storage(options)
