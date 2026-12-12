"""The state store: the contract an engine meets to run incremental pipelines
(#1189).

Internal: not part of sverify's public API. An engine's plugin names its
runtime (`ProfilePlugin.runtime`, a `sverify.profiles.Runtime`), whose
instances are its stores; `store_for` makes one. sverify holds no state
of its own and picks no store. `sverify._state` adds up states (`Merger`).
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from sverify.profiles import Runtime

type State = Any
"""A weighted table as the engine holds it: its store's handle (`Runtime`'s
`S`), opaque to sverify, which passes it between the engine's store and its
runner."""


MERGE_A, MERGE_B = "$merge_a", "$merge_b"
"""The names of the two tables the merge plan reads (`sverify._state.Merger`)."""


def store_for(engine: object) -> Runtime[Any]:
    """The store of the engine a view's plans run on: an instance of its
    plugin's `Runtime`.

    Raises:
        ValueError: The engine's plugin has no runtime, so it keeps no
            pipeline state.
    """
    from sverify import profiles

    plugin = profiles.find(engine)
    name = plugin.engine if plugin is not None else engine
    if plugin is None or plugin.runtime is None:
        runtimes = sorted(p.engine for p in profiles.plugins().values() if p.runtime is not None)
        raise ValueError(
            f"{name!r} has no runtime (its plugin has no ProfilePlugin.runtime), "
            "so it refreshes no node: refresh on an engine with one"
            + (f" ({', '.join(map(repr, runtimes))})" if runtimes else "")
        )
    return plugin.runtime()
