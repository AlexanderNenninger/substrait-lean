"""Snowflake's SQL dialect (`sverify.sql.snowflake`), a writer-only record.
A package that brings Snowflake's profile registers a record of its own,
which replaces this one whole (`sverify.profiles.plugins`).
"""

from __future__ import annotations

from typing import Any

from sverify._unsupported import RANGE_GUARD, SNOWFLAKE_OUT_OF_TREE
from sverify.profiles import ProfilePlugin


def _dialect() -> Any:
    from sverify.sql.snowflake import SNOWFLAKE

    return SNOWFLAKE


PLUGIN = ProfilePlugin(
    "snowflake",
    title="Snowflake",
    dialect=_dialect,
    refuses={
        "sverify_raise": (
            "Snowflake's SQL of the date guards grows past what it runs: a date from "
            "columns writes 208 MB of nested CASEs",
            SNOWFLAKE_OUT_OF_TREE,
        )
    },
    guards=(RANGE_GUARD,),
)
