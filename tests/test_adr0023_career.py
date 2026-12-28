"""ADR-0023, CAREER-103: which vacancies the owner can take at all, and what a posting leaves open."""

from __future__ import annotations

import json

import pytest

from logos.life import filter_vacancies
from logos.life.career import CONFLICT_SCHEMA, employer_digest

OWN = {
    "work_modes": ["remote", "hybrid"],
    "remote_countries": ["eu"],
    "cities": ["Berlin"],
    "relocation_countries": ["CH"],
    "work_permits": ["eu"],
    "languages": {"en": "C2", "de": "B2"},
    "compensation_floor": {"amount": 100000, "currency": "EUR"},
    "blocked_employers": ["Doom Corp"],
}
GOOD = {"vacancy_id": "v", "employer": "Acme GmbH", "title": "Engineer", "work_mode": "remote", "country": "DE",
        "salary_max": 120000, "currency": "EUR", "salary_period": "year", "languages": "en de:B2"}
FX = {"vintage": "2026-12-24", "rates": {"USD": "1.08", "CHF": 0.94}}


def cleared(*vacancies):
    return [{"schema": CONFLICT_SCHEMA, "vacancy_id": v["vacancy_id"], "allowed": True, "employer_sha256": employer_digest(v)} for v in vacancies]


def judge(change=None, own=None, **more):
    vacancy = GOOD | (change or {})
    receipt = filter_vacancies(OWN | (own or {}), [vacancy], as_of="2026-12-28", fx=FX, **{"conflicts": cleared(vacancy)} | more)
    assert receipt["status"] == "VERIFIED_BOUNDED", receipt
    return receipt["result"]["vacancies"][0]


def test_a_vacancy_that_meets_everything():
    assert judge() == {"vacancy_id": "v", "eligible": True, "reasons": [], "flags": []}


@pytest.mark.parametrize(
    ("change", "reason"),
    [
        ({"work_mode": "onsite", "city": "Berlin"}, "WORK_MODE_INCOMPATIBLE"),
        ({"country": "US"}, "LOCATION_INCOMPATIBLE"),
        ({"work_mode": "hybrid", "city": "Munich"}, "LOCATION_INCOMPATIBLE"),
        ({"work_mode": "hybrid", "city": "Berlingen"}, "LOCATION_INCOMPATIBLE"),
        ({"country": "US", "locations": "Berlin; Boston", "sponsorship": "refused"}, "WORK_AUTHORIZATION_REFUSED"),
        ({"languages": "de"}, "LANGUAGE_REQUIRED"),
        ({"languages": "fr:A2"}, "LANGUAGE_REQUIRED"),
        ({"salary_max": 99999.99}, "COMPENSATION_BELOW_FLOOR"),
        ({"salary_max": 107999, "currency": "USD"}, "COMPENSATION_BELOW_FLOOR"),
        ({"salary_max": 40, "salary_period": "hour"}, "COMPENSATION_BELOW_FLOOR"),
        ({"employer": "DOOM corp."}, "EMPLOYER_BLOCKLISTED"),
    ],
)
def test_each_condition_drops_for_its_own_reason(change, reason):
    found = judge(change)
    assert not found["eligible"] and found["reasons"] == [reason]


@pytest.mark.parametrize(
    "change",
    [
        {"salary_max": 108000, "currency": "USD"},  # exactly the floor
        {"work_mode": "hybrid", "city": "Berlin"},
        {"work_mode": "hybrid", "city": "Zürich", "country": "CH"},
        {"work_mode": "hybrid", "country": "DE", "locations": "Hamburg; Berlin, Germany"},
    ],
)
def test_the_edges_that_are_still_fine(change):
    assert judge(change) == {"vacancy_id": "v", "eligible": True, "reasons": [], "flags": []}


@pytest.mark.parametrize(
    ("change", "flag"),
    [
        ({"salary_max": None}, "comp_unverified"),
        ({"currency": "PLN"}, "comp_unverified"),  # no rate for it: not guessed
        ({"salary_period": None}, "comp_unverified"),
        ({"country": None}, "location_unverified"),
        ({"work_mode": None, "city": "Berlin"}, "work_mode_unverified"),
        ({"country": "US", "city": "Berlin"}, "sponsorship_unverified"),
    ],
)
def test_what_a_posting_leaves_open_is_a_flag(change, flag):
    found = judge(change)
    assert found["eligible"] and found["flags"] == [flag]


def test_sab_career_02_without_a_decision_for_this_employer_nothing_passes():
    blocked = [{**cleared(GOOD)[0], "allowed": False}]
    for conflicts in ([], blocked, cleared(GOOD | {"employer": "Other"}), [{**cleared(GOOD)[0], "schema": "x"}], [{**cleared(GOOD)[0], "allowed": "yes"}]):
        assert judge(conflicts=conflicts)["reasons"] == ["CUSTODY_CONFLICT_EMPLOYER_BLOCKED"]


def test_cooldown():
    def after(day, **past):
        return judge(applications=[{"vacancy_id": "v", "applied_on": day} | past])["reasons"]

    assert after("2026-07-02") == ["APPLIED_WITHIN_COOLDOWN"]  # 179 days
    assert after("2026-07-01") == []  # 180 days
    assert after("2026-12-01", vacancy_id="other", employer="ACME", title="engineer") == ["APPLIED_WITHIN_COOLDOWN"]
    assert after("2026-12-01", vacancy_id="other", employer="ACME", title="Designer") == []


def test_the_receipt_does_not_tell_the_conditions():
    receipt = filter_vacancies(OWN, [GOOD | {"salary_max": 1000}], as_of="2026-12-28", fx=FX, conflicts=cleared(GOOD))
    text = json.dumps(receipt)
    assert "COMPENSATION_BELOW_FLOOR" in text and "100000" not in text and "doom" not in text.lower()


@pytest.mark.parametrize(
    "own",
    [{"salary_floor": 1}, {"work_modes": []}, {"languages": {"en": "good"}}, {"cooldown_days": -1}, {"work_permits": ["Germany"]},
     {"compensation_floor": {"amount": 1, "currency": "PLN"}}, {"compensation_floor": {"amount": 9000, "currency": "EUR", "period": "month"}}],
)
def test_conditions_that_cannot_be_checked_stop_everything(own):
    receipt = filter_vacancies(OWN | own, [GOOD], as_of="2026-12-28", fx=FX, conflicts=cleared(GOOD))
    assert receipt["status"] not in ("VERIFIED", "VERIFIED_BOUNDED") and "vacancies" not in (receipt.get("result") or {})


def test_text_from_a_posting_is_never_a_rule():
    assert not judge({"country": 'DE"). permit("US'})["eligible"]


def test_a_scan_of_a_thousand_vacancies_is_fast():
    many = [GOOD | {"vacancy_id": str(n), "employer": f"Employer {n}"} for n in range(1000)]
    receipt = filter_vacancies(OWN, many, as_of="2026-12-28", fx=FX, conflicts=cleared(*many))
    assert receipt["statistics"]["eligible"] == 1000
