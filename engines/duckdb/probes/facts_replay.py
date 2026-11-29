"""Run each recorded SQL query of DuckDB facts again, beside what the fact recorded.

Run: python facts_replay.py duckdb-R7,duckdb-corr,...   (from the repository root)

For each fact, every evidence entry with `sql` runs on an in-process DuckDB under
`TimeZone = 'UTC'`; the result is printed under the recorded `observed`. Comparing the
two is a reading, since `observed` is often prose. Entries that need a table or file
the fact describes but does not create fail here, and are checked another way.
"""

import json
import sys
from pathlib import Path

import duckdb

FACTS = Path(__file__).resolve().parents[1] / "facts"


def main() -> None:
    print("duckdb", duckdb.__version__)
    for fact in sys.argv[1].split(","):
        d = json.loads((FACTS / f"{fact}.json").read_text(encoding="utf-8"))
        entries = [
            (e["sql"], e.get("observed"))
            for p in d.get("provenance", [])
            for e in p.get("evidence", [])
            if isinstance(e, dict) and e.get("sql")
        ]
        print(f"\n### {fact}: {d['title']} ({len(entries)} queries)")
        for sql, observed in entries:
            con = duckdb.connect()
            con.execute("SET TimeZone = 'UTC'")
            try:
                got = repr(con.sql(sql).fetchall())
            except duckdb.Error as e:
                got = f"{type(e).__name__}: {str(e).splitlines()[0]}"
            print(f"- sql: {sql}\n  recorded: {observed}\n  now:      {got}")


if __name__ == "__main__":
    main()
