"""The process's DuckDB database (`sverify._duckdb`): a resident's weakref
finalizer queues it to be dropped (`forget`), and the garbage collector may
run it while this thread holds the module's lock, inside `cursor` or
`collect`. That deadlocked the process (tests hung in `cursor`)."""

import threading

from sverify import _duckdb


def run(fn) -> bool:
    """Whether `fn` returns within ten seconds."""
    t = threading.Thread(target=fn, daemon=True)
    t.start()
    t.join(10)
    return not t.is_alive()


def test_forget_while_the_lock_is_held():
    def finalizer_inside_cursor():
        with _duckdb._LOCK:  # as in `cursor`, when the collector runs
            _duckdb.forget("sverify_gone", "TABLE")

    assert run(finalizer_inside_cursor)
    assert ("sverify_gone", "TABLE") in _duckdb._GONE
    _duckdb.collect(_duckdb.cursor())
    assert ("sverify_gone", "TABLE") not in _duckdb._GONE


def test_each_owner_keeps_its_own_cursor_until_reset():
    """`shared_cursor` (#3396, R3): an owner gets the same cursor across calls,
    another owner a cursor of its own, and `reset` drops them all."""
    with _duckdb.shared_cursor("test.a") as a:
        a.execute("SET threads = 3")
    with _duckdb.shared_cursor("test.a") as again, _duckdb.shared_cursor("test.b") as b:
        assert again is a and b is not a
        assert again.execute("SELECT current_setting('threads')").fetchone() == (3,)
    _duckdb.reset()
    with _duckdb.shared_cursor("test.a") as after:
        assert after is not a
