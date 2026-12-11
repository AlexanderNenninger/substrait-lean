"""A right-only conjunct of a join's ON filters the right input (#3193).

dbt_hubspot picks one contact per email with `row_number() = 1` in the ON of
a left join. The key analysis reads that conjunct as a filter on the right
side, so the rank column is pinned and `(email, sr)` is a key of it.
"""

import ibis
import pytest

import sverify as sv

BASE = ibis.table({"sr": "string", "event_id": "int64", "email": "string"}, name="base")
CONTACTS = ibis.table(
    {"sr": "string", "contact_id": "int64", "email": "string", "created": "int64"},
    name="contacts",
)
REQUIRES = {"base": [sv.unique("sr", "event_id")]}


def _ranked(contacts):
    window = ibis.window(
        group_by=["email", "sr"], order_by=[ibis.desc("created"), ibis.desc("contact_id")]
    )
    return contacts.filter(contacts.email.notnull()).mutate(rk=ibis.row_number().over(window))


def _joined(base, contacts, how, *, on_rank=True, extra=()):
    r = _ranked(contacts)
    on = [base.email == r.email, base.sr == r.sr, *extra]
    if on_rank:
        on.append(r.rk == 0)
    return base.join(r, on, how=how).select(base.sr, base.event_id, r.contact_id)


@pytest.mark.parametrize("how", ["left", "inner"])
def test_a_rank_in_on_keeps_the_left_key(how):
    report = sv.verify(
        _joined(BASE, CONTACTS, how),
        requires=REQUIRES,
        ensures=[sv.unique("sr", "event_id")],
    )
    assert report.verdict == sv.Verdict.PROVED


def test_without_the_rank_the_key_is_lost():
    report = sv.verify(
        _joined(BASE, CONTACTS, "left", on_rank=False),
        requires=REQUIRES,
        ensures=[sv.unique("sr", "event_id")],
    )
    assert report.verdict == sv.Verdict.UNPROVED


def test_a_left_only_conjunct_of_a_left_join_pins_nothing():
    # `base.sr = 'a'` pads the other left rows with NULLs; it does not drop
    # them, so `event_id` alone is not a key of the result.
    report = sv.verify(
        _joined(BASE, CONTACTS, "left", extra=[BASE.sr == "a"]),
        requires=REQUIRES,
        ensures=[sv.unique("event_id")],
    )
    assert report.verdict == sv.Verdict.UNPROVED
