"""Which vacancies the owner can take at all: the hard filter of ``/job-match`` (ADR-0023, CAREER-103).

The conditions come from the personal vault: the lowest salary, places, blocked employers, permits, languages. They are
evaluated here, in this process, and never reach a language model. The receipt has the digest of the input and names the
rules that dropped a vacancy, not the values behind them: ``COMPENSATION_BELOW_FLOOR`` does not say what the floor is.

What a posting does not say is a flag for a person and never a reason to drop it or to let it pass in silence:
``comp_unverified`` instead of a guessed salary. There is one exception. A vacancy needs the decision of Noesis that its
employer is no client under NDA, made for this same employer. Without one it is dropped (CAREER-INV-02).

Clingo derives which rules fire. Z3 compares the salaries, as exact fractions: a converted amount that is a cent below the
floor is below the floor.
"""

from __future__ import annotations

import hashlib
import json
import re
import time
from collections import Counter
from collections.abc import Mapping, Sequence
from datetime import date
from fractions import Fraction
from typing import Any

import clingo
import z3

from ..contracts import LogosError
from ..receipt import BOUNDED, Backend, Outcome, Subject, claim, issue
from ..runners import optimize
from ..runners.process import Limits

ELIGIBILITY_SCHEMA = "aristoteles.career.eligibility-v1"
CONFLICT_SCHEMA = "aristoteles.career.employer_conflict-v1"
MOST_VACANCIES = 5000
DEFAULT_COOLDOWN_DAYS = 180

#: ``eu`` in a list of countries: the members of the EU and the EEA, and Switzerland, where the same freedom to work holds.
EU = (
    "AT", "BE", "BG", "CH", "CY", "CZ", "DE", "DK", "EE", "ES", "FI", "FR", "GR", "HR", "HU", "IE", "IS", "IT", "LI", "LT", "LU",
    "LV", "MT", "NL", "NO", "PL", "PT", "RO", "SE", "SI", "SK",
)
#: Upper bounds, so that the highest possible reading of a posting is compared with the floor.
PER_YEAR = {"year": 1, "month": 14, "week": 52, "day": 260, "hour": 2080}
LEVELS = ("A1", "A2", "B1", "B2", "C1", "C2")

_RULES = """
drop(V, "CUSTODY_CONFLICT_EMPLOYER_BLOCKED") :- vacancy(V), not cleared(V).
drop(V, "EMPLOYER_BLOCKLISTED") :- blocked(V).
drop(V, "APPLIED_WITHIN_COOLDOWN") :- applied(V, Days), cooldown(C), Days < C.

place(V) :- mode(V, remote), country(V, C), remote_from(C).
place(V) :- in_city(V).
place(V) :- country(V, C), relocate_to(C).
drop(V, "LOCATION_INCOMPATIBLE") :- vacancy(V), not place(V), has_country(V).
flag(V, "location_unverified") :- vacancy(V), not place(V), not has_country(V).
has_country(V) :- country(V, _).
flag(V, "work_mode_unverified") :- vacancy(V), not mode(V, _).
drop(V, "WORK_MODE_INCOMPATIBLE") :- mode(V, M), not accepts(M).

may_work(V) :- country(V, C), permit(C).
drop(V, "WORK_AUTHORIZATION_REFUSED") :- has_country(V), not may_work(V), sponsorship(V, refused).
flag(V, "sponsorship_unverified") :- has_country(V), not may_work(V), not sponsorship(V, _).

drop(V, "LANGUAGE_REQUIRED") :- needs(V, L, Level), not enough(L, Level).
enough(L, Level) :- speaks(L, Have), needs(_, L, Level), Have >= Level.

drop(V, "COMPENSATION_BELOW_FLOOR") :- below_floor(V).
flag(V, "comp_unverified") :- comp_unknown(V).
"""
_LEGAL_FORM = re.compile(
    r"\b(?:gmbh|ag|se|kg|kgaa|ug|ev|inc|incorporated|llc|ltd|limited|plc|corp|corporation|co|bv|nv|sa|sas|sarl|srl|spa|ab|oy|as|aps)\b\.?"
)


def _text(value: Any) -> str:
    return str(clingo.String(str(value)))


def _name(value: Any) -> str:
    lowered = str(value).lower()
    return " ".join(re.findall(r"[^\W_]+", _LEGAL_FORM.sub(" ", lowered))) or " ".join(re.findall(r"[^\W_]+", lowered))


def employer_digest(vacancy: Mapping[str, Any]) -> str:
    """The same digest as ``noesis.kg.career.employer_digest``: it ties the decision about a client to this employer."""
    keys = ("employer", "employer_domain", "employer_d000_id", "lei", "wikidata_qid", "ror_id")
    names = sorted({str(v).strip() for k in keys if isinstance(v := vacancy.get(k), str) and v.strip()})
    return hashlib.sha256(json.dumps(names, ensure_ascii=False).encode()).hexdigest()


def _bad(message: str) -> LogosError:
    return LogosError("INVALID_DOCUMENT", message)


def _countries(value: Any, label: str) -> list[str]:
    if not isinstance(value, list) or any(not isinstance(c, str) or not re.fullmatch("[A-Za-z]{2}", c) for c in value):
        raise _bad(f"{label} is a list of two-letter country codes, or eu")
    return sorted({c for given in value for c in (EU if given.lower() == "eu" else (given.upper(),))})


def _day(value: Any, label: str) -> date:
    try:
        return date.fromisoformat(str(value)[:10])
    except ValueError:
        raise _bad(f"{label} is a date like 2026-12-28") from None


def _amount(value: Any, label: str) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, float, str)):
        raise _bad(f"{label} is a number")
    try:
        found = Fraction(str(value))
    except (ValueError, ZeroDivisionError):
        raise _bad(f"{label} is a number") from None
    if found <= 0:
        raise _bad(f"{label} is more than 0")
    return found


def _in_euro(amount: Fraction, currency: str, rates: Mapping[str, Any]) -> Fraction | None:
    """``rates`` are units for one euro, the way the ECB states them. Without the rate of a currency: None."""
    if currency == "EUR":
        return amount
    return amount / _amount(rates[currency], f"fx.rates.{currency}") if currency in rates else None


def _below(offers: Mapping[int, Fraction], floor: Fraction, seconds: float) -> list[int]:
    """The vacancies whose highest pay does not reach the floor. One question to Z3 for all of them."""
    solver = z3.Solver()
    solver.set("timeout", max(1, int(seconds * 1000)))
    least = z3.RealVal(str(floor))
    reaches = {number: z3.Bool(f"reaches_{number}") for number in offers}
    solver.add(*(reaches[number] == (z3.RealVal(str(offer)) >= least) for number, offer in offers.items()))
    if solver.check() != z3.sat:
        raise LogosError("TIMEOUT", "z3: no answer in time")
    model = solver.model()
    return [number for number, literal in reaches.items() if not z3.is_true(model.eval(literal, model_completion=True))]


def _own_facts(own: Mapping[str, Any]) -> list[str]:
    known = {"work_modes", "remote_countries", "cities", "relocation_countries", "compensation_floor", "work_permits",
             "languages", "blocked_employers", "cooldown_days"}
    if unknown := sorted(set(own) - known):
        # A misspelled condition would otherwise be a condition nobody checks.
        raise _bad(f"unknown conditions: {', '.join(unknown)}")
    modes = own.get("work_modes", ["remote", "hybrid", "onsite"])
    if not isinstance(modes, list) or not modes or set(modes) - {"remote", "hybrid", "onsite"}:
        raise _bad("work_modes is a list of remote, hybrid and onsite")
    cooldown = own.get("cooldown_days", DEFAULT_COOLDOWN_DAYS)
    if isinstance(cooldown, bool) or not isinstance(cooldown, int) or cooldown < 0:
        raise _bad("cooldown_days is a whole number of days")
    languages = own.get("languages", {})
    if not isinstance(languages, Mapping) or any(level not in LEVELS for level in languages.values()):
        raise _bad(f"languages maps a language to one of {', '.join(LEVELS)}")
    return [
        f"cooldown({cooldown}).",
        *(f"accepts({mode})." for mode in modes),
        *(f"remote_from({_text(c)})." for c in _countries(own.get("remote_countries", []), "remote_countries")),
        *(f"relocate_to({_text(c)})." for c in _countries(own.get("relocation_countries", []), "relocation_countries")),
        *(f"permit({_text(c)})." for c in _countries(own.get("work_permits", []), "work_permits")),
        *(f"speaks({_text(str(k).lower())}, {LEVELS.index(v)})." for k, v in languages.items()),
    ]


def filter_vacancies(
    conditions: Mapping[str, Any],
    vacancies: Sequence[Mapping[str, Any]],
    *,
    conflicts: Sequence[Mapping[str, Any]],
    as_of: str,
    applications: Sequence[Mapping[str, Any]] = (),
    fx: Mapping[str, Any] | None = None,
    name: str = "career_eligibility",
    limits: Limits = Limits(seconds=1.5),  # noqa: B008
) -> dict[str, Any]:
    """Say for each vacancy whether it is ``eligible``, why it was dropped, and what a person has to find out.

    ``conditions``: from the personal vault. ``vacancies``: rows of Metron's ``job_vacancies``. ``conflicts``: what
    ``check_employer_conflict`` of Noesis said about each. ``fx``: {"vintage": ..., "rates": {"USD": 1.08}} from Metron.
    """

    def run() -> Outcome:
        started = time.monotonic()
        if not isinstance(conditions, Mapping) or not isinstance(vacancies, Sequence):
            raise _bad("conditions is an object and vacancies a list")
        if not 1 <= len(vacancies) <= MOST_VACANCIES:
            raise _bad(f"1 to {MOST_VACANCIES} vacancies are filtered at once")
        ids = [str(v.get("vacancy_id") or "") for v in vacancies]
        if "" in ids or len(set(ids)) != len(ids):
            raise _bad("each vacancy has a vacancy_id of its own")
        today, rates = _day(as_of, "as_of"), dict((fx or {}).get("rates") or {})
        facts = _own_facts(conditions)
        floor = None
        if given := conditions.get("compensation_floor"):
            if given.get("period", "year") != "year":
                raise _bad("compensation_floor is an amount per year")
            floor = _in_euro(_amount(given.get("amount"), "compensation_floor.amount"), str(given.get("currency")), rates)
            if floor is None:
                raise _bad(f"fx.rates has no {given.get('currency')}, the currency of the floor")
        cities = {_name(c) for c in conditions.get("cities", [])}
        blocked = {_name(e) for e in conditions.get("blocked_employers", [])}
        offers: dict[int, Fraction] = {}
        decided = {str(c.get("vacancy_id")): c for c in conflicts}

        for number, vacancy in enumerate(vacancies):
            facts.append(f"vacancy({number}).")
            decision = decided.get(ids[number], {})
            if (decision.get("schema") == CONFLICT_SCHEMA and decision.get("allowed") is True
                    and decision.get("employer_sha256") == employer_digest(vacancy)):
                facts.append(f"cleared({number}).")
            domain = str(vacancy.get("employer_domain") or "").lower()
            if blocked & {_name(vacancy.get("employer") or ""), _name(domain)} - {""}:
                facts.append(f"blocked({number}).")
            if mode := vacancy.get("work_mode"):
                if mode not in ("remote", "hybrid", "onsite"):
                    raise _bad(f"{ids[number]}: unknown work_mode")
                facts.append(f"mode({number}, {mode}).")
            if country := vacancy.get("country"):
                facts.append(f"country({number}, {_text(str(country).upper())}).")
            places = f" {_name(vacancy.get('city') or '')} | {' | '.join(_name(p) for p in re.split('[;,|/]', str(vacancy.get('locations') or '')))} "
            if any(f" {city} " in places for city in cities):
                facts.append(f"in_city({number}).")
            if (sponsorship := vacancy.get("sponsorship")) in ("offered", "refused"):
                facts.append(f"sponsorship({number}, {sponsorship}).")
            for need in str(vacancy.get("languages") or "").split():
                language, _, level = need.partition(":")
                # "Fluent German" without a level is what C1 describes.
                facts.append(f"needs({number}, {_text(language.lower())}, {LEVELS.index(level) if level in LEVELS else 4}).")
            for past in applications:
                same = past.get("vacancy_id") == ids[number] or (
                    _name(past.get("employer") or "") == _name(vacancy.get("employer") or "") != ""
                    and _name(past.get("title") or "") == _name(vacancy.get("title") or "") != "")
                if same:
                    ago = (today - _day(past.get("applied_on"), "applied_on")).days
                    facts.append(f"applied({number}, {max(0, ago)}).")
            if floor is not None:
                top, currency, per = vacancy.get("salary_max"), vacancy.get("currency"), vacancy.get("salary_period")
                offer = (_in_euro(_amount(top, f"{ids[number]}: salary_max") * PER_YEAR[per], str(currency), rates)
                         if top is not None and currency and per in PER_YEAR else None)
                if offer is None:
                    facts.append(f"comp_unknown({number}).")
                else:
                    offers[number] = offer

        if floor is not None and offers:
            facts += [f"below_floor({number})." for number in _below(offers, floor, limits.seconds)]
        found = optimize.Asp(_RULES, facts, started + limits.seconds).solve()
        if found is None:
            raise LogosError("SOLVER_ERROR", "clingo: the rules have no model")
        dropped: dict[int, list[str]] = {}
        flags: dict[int, list[str]] = {}
        for symbol in found[0]:
            if symbol.name in ("drop", "flag"):
                target = dropped if symbol.name == "drop" else flags
                target.setdefault(symbol.arguments[0].number, []).append(symbol.arguments[1].string)
        rows = [{"vacancy_id": ids[n], "eligible": n not in dropped, "reasons": sorted(dropped.get(n, [])),
                 "flags": sorted(flags.get(n, []))} for n in range(len(ids))]
        return Outcome(
            BOUNDED,
            bounds={"vacancies": len(ids)},
            claims=[claim("every_vacancy_is_decided", BOUNDED), claim("no_client_under_nda_passes", BOUNDED)],
            statistics={"eligible": sum(bool(r["eligible"]) for r in rows),
                        "dropped": dict(sorted(Counter(reason for r in dropped.values() for reason in r).items()))},
            result={"schema": ELIGIBILITY_SCHEMA, "custody_tier": "personal_vault", "as_of": today.isoformat(),
                    "fx_vintage": (fx or {}).get("vintage"), "vacancies": rows},
        )

    content = {"conditions": conditions, "vacancies": list(vacancies), "conflicts": list(conflicts), "as_of": as_of,
               "applications": list(applications), "fx": fx}
    return issue(Subject(name, "optimization", content), Backend("clingo+z3", f"{clingo.__version__}+{z3.get_version_string()}"), run)
