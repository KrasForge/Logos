import copy
import json

import pytest
from conftest import ROOT, claims

from logos import catalog, cli
from logos.contracts import LogosError
from logos.kg_cutset import (
    DerivationStep,
    lower_derivation_dag,
    lower_epistemic_cutset,
    minimal_support_sets,
    solve_epistemic_cutset,
)
from logos.runners import datalog, optimize
from logos.runners.datalog import Program, solve
from logos.runners.process import Limits

KG_MODELS = ROOT / "models/kg"


def load_model(name: str) -> dict:
    return json.loads((KG_MODELS / name).read_text(encoding="utf-8"))


def solve_with_souffle_parity(rules: str, facts: dict, outputs: list[str]) -> dict[str, set[tuple]]:
    program = Program.read(rules, facts)
    py_model = solve(program)
    py_out = {name: py_model.relations[name] for name in outputs}
    souffle_out = datalog.souffle(program, outputs, Limits())
    assert souffle_out == py_out
    return py_out


# --- KG Datalog: effective_control.json ---


@pytest.mark.tool("souffle")
def test_effective_control_golden_and_souffle_parity():
    document = load_model("effective_control.json")
    found = datalog.run(document)
    assert found["status"] == "VERIFIED_BOUNDED"
    assert claims(found) == {"matches_golden": "VERIFIED_BOUNDED", "souffle_agrees": "VERIFIED_BOUNDED"}
    assert found["result"]["derived"]["cyclic_control"] == [["shell_a"], ["shell_b"], ["shell_c"]]
    assert found["result"]["derived"]["sanctions_exposed"] == [
        ["shell_a", "ubo_sanctioned"],
        ["shell_b", "ubo_sanctioned"],
        ["shell_c", "ubo_sanctioned"],
        ["sub_vendor", "ubo_sanctioned"],
    ]
    assert found["result"]["derived"]["supply_chain_exposed"] == [
        ["app_core", "sub_vendor", "ubo_sanctioned"],
        ["lib_crypto", "sub_vendor", "ubo_sanctioned"],
    ]
    assert found["result"]["derived"]["procurement_exposed"] == [["award_2026_01", "sub_vendor", "ubo_sanctioned"]]
    assert catalog.check_file(KG_MODELS / "effective_control.json")["status"] == "VERIFIED_BOUNDED"


@pytest.mark.tool("souffle")
def test_effective_control_cyclic_ownership_terminates_cleanly():
    rules = load_model("effective_control.json")["rules"]
    facts = {
        "ownership_edge": [
            ["e1", "a", "b", 60],
            ["e2", "b", "c", 55],
            ["e3", "c", "a", 50],
        ],
        "control_edge": [],
        "superseded": [],
        "refuted": [],
        "sanctioned": [["a"]],
        "depends_on": [],
        "procurement_award": [],
    }
    derived = solve_with_souffle_parity(rules, facts, ["effective_control", "cyclic_control", "sanctions_exposed"])
    assert derived["effective_control"] == {
        (x, y) for x in ("a", "b", "c") for y in ("a", "b", "c")
    }
    assert derived["cyclic_control"] == {("a",), ("b",), ("c",)}
    assert derived["sanctions_exposed"] == {("b", "a"), ("c", "a")}


@pytest.mark.tool("souffle")
def test_effective_control_respects_threshold_supersession_and_refutation():
    rules = load_model("effective_control.json")["rules"]
    base_facts = {
        "ownership_edge": [
            ["e1", "ubo", "mid", 50],
            ["e2", "mid", "sub", 51],
            ["e3", "ubo", "minor", 49],
        ],
        "control_edge": [],
        "superseded": [],
        "refuted": [],
        "sanctioned": [["ubo"]],
        "depends_on": [["app", "sub"], ["app", "minor"]],
        "procurement_award": [["aw1", "sub"], ["aw2", "minor"]],
    }
    active = solve_with_souffle_parity(
        rules,
        base_facts,
        ["effective_control", "sanctions_exposed", "supply_chain_exposed", "procurement_exposed"],
    )
    assert active["effective_control"] == {("ubo", "mid"), ("mid", "sub"), ("ubo", "sub")}
    assert active["sanctions_exposed"] == {("mid", "ubo"), ("sub", "ubo")}
    assert active["supply_chain_exposed"] == {("app", "sub", "ubo")}
    assert active["procurement_exposed"] == {("aw1", "sub", "ubo")}

    # Superseding e1 breaks transitive control and downstream sanctions/supply-chain/procurement exposure.
    superseded_facts = {**base_facts, "superseded": [["e1"]]}
    after_sup = solve_with_souffle_parity(
        rules,
        superseded_facts,
        ["effective_control", "sanctions_exposed", "supply_chain_exposed", "procurement_exposed"],
    )
    assert after_sup["effective_control"] == {("mid", "sub")}
    assert after_sup["sanctions_exposed"] == set()
    assert after_sup["supply_chain_exposed"] == set()
    assert after_sup["procurement_exposed"] == set()

    # Refuting e2 breaks sub exposure while preserving ubo -> mid.
    refuted_facts = {**base_facts, "refuted": [["e2"]]}
    after_ref = solve_with_souffle_parity(
        rules,
        refuted_facts,
        ["effective_control", "sanctions_exposed", "supply_chain_exposed", "procurement_exposed"],
    )
    assert after_ref["effective_control"] == {("ubo", "mid")}
    assert after_ref["sanctions_exposed"] == {("mid", "ubo")}
    assert after_ref["supply_chain_exposed"] == set()
    assert after_ref["procurement_exposed"] == set()


@pytest.mark.tool("souffle")
def test_effective_control_sabotage_missing_recursive_rule_is_refuted():
    broken = copy.deepcopy(load_model("effective_control.json"))
    broken["rules"] = broken["rules"].replace(
        "effective_control(C, T) :- effective_control(C, M), active_control(M, T).\n",
        "",
    )
    found = datalog.run(broken)
    assert found["status"] == "REFUTED"
    assert claims(found)["matches_golden"] == "REFUTED"
    assert claims(found)["souffle_agrees"] == "VERIFIED_BOUNDED"
    assert found["result"]["derived"]["procurement_exposed"] == []


# --- KG Datalog: bitemporal_conflict.json ---


@pytest.mark.tool("souffle")
def test_bitemporal_conflict_golden_and_souffle_parity():
    document = load_model("bitemporal_conflict.json")
    found = datalog.run(document)
    assert found["status"] == "VERIFIED_BOUNDED"
    assert claims(found) == {"matches_golden": "VERIFIED_BOUNDED", "souffle_agrees": "VERIFIED_BOUNDED"}
    assert found["result"]["derived"]["functional_conflict"] == [
        ["beta_holdings", "headquartered_in", "b1", "zurich", "b2", "dublin"]
    ]
    assert found["result"]["derived"]["stance_conflict"] == [
        ["epsilon_org", "headquartered_in", "london", "e1", "e2"]
    ]
    assert catalog.check_file(KG_MODELS / "bitemporal_conflict.json")["status"] == "VERIFIED_BOUNDED"


@pytest.mark.tool("souffle")
@pytest.mark.parametrize(
    ("first_range", "second_range"),
    [
        ((2020, 2022), (2023, 2026)),
        (("2020-01-01", "2022-12-31"), ("2023-01-01", "2026-12-31")),
    ],
)
def test_bitemporal_non_overlapping_transitions_produce_zero_conflicts(first_range, second_range):
    rules = load_model("bitemporal_conflict.json")["rules"]
    facts = {
        "as_of": [["2026-12-25"]],
        "functional_predicate": [["headquartered_in"]],
        "assertion": [
            ["a1", "acme_corp", "headquartered_in", "berlin", "SUPPORTS", first_range[0], first_range[1]],
            ["a2", "acme_corp", "headquartered_in", "vienna", "SUPPORTS", second_range[0], second_range[1]],
        ],
        "recorded": [
            ["a1", "2021-01-01"],
            ["a2", "2023-02-01"],
        ],
        "superseded_at": [],
    }
    derived = solve_with_souffle_parity(rules, facts, ["active_support", "functional_conflict", "stance_conflict"])
    assert len(derived["active_support"]) == 2
    assert derived["functional_conflict"] == set()
    assert derived["stance_conflict"] == set()


@pytest.mark.tool("souffle")
@pytest.mark.parametrize(
    ("first_range", "second_range"),
    [
        ((2020, 2022), (2022, 2026)),
        ((2020, 2024), (2023, 2026)),
        (("2020-01-01", "2023-06-30"), ("2023-01-01", "2026-12-31")),
    ],
)
def test_bitemporal_overlapping_headquartered_in_sabotage_emits_exact_conflict(first_range, second_range):
    rules = load_model("bitemporal_conflict.json")["rules"]
    facts = {
        "as_of": [["2026-12-25"]],
        "functional_predicate": [["headquartered_in"]],
        "assertion": [
            ["a1", "acme_corp", "headquartered_in", "berlin", "SUPPORTS", first_range[0], first_range[1]],
            ["a2", "acme_corp", "headquartered_in", "vienna", "SUPPORTS", second_range[0], second_range[1]],
        ],
        "recorded": [
            ["a1", "2021-01-01"],
            ["a2", "2023-02-01"],
        ],
        "superseded_at": [],
    }
    derived = solve_with_souffle_parity(rules, facts, ["functional_conflict", "stance_conflict"])
    assert derived["functional_conflict"] == {
        ("acme_corp", "headquartered_in", "a1", "berlin", "a2", "vienna")
    }
    assert derived["stance_conflict"] == set()


@pytest.mark.tool("souffle")
def test_bitemporal_supersession_and_transaction_time_cutoff():
    rules = load_model("bitemporal_conflict.json")["rules"]
    base_facts = {
        "functional_predicate": [["headquartered_in"]],
        "assertion": [
            ["g1", "gamma_inc", "headquartered_in", "paris", "SUPPORTS", 2021, 2025],
            ["g2", "gamma_inc", "headquartered_in", "lyon", "SUPPORTS", 2021, 2025],
        ],
        "recorded": [
            ["g1", "2021-05-01"],
            ["g2", "2024-02-01"],
        ],
        "superseded_at": [
            ["g1", "2024-03-01"],
        ],
    }
    # Before g2 is recorded: only g1 is visible -> no conflict.
    early = solve_with_souffle_parity(rules, {**base_facts, "as_of": [["2024-01-15"]]}, ["functional_conflict"])
    assert early["functional_conflict"] == set()

    # Between g2 recorded and g1 superseded: both are active -> conflict emitted.
    during = solve_with_souffle_parity(rules, {**base_facts, "as_of": [["2024-02-15"]]}, ["functional_conflict"])
    assert during["functional_conflict"] == {
        ("gamma_inc", "headquartered_in", "g1", "paris", "g2", "lyon")
    }

    # At or after g1 superseded: g1 is superseded -> conflict resolved.
    after = solve_with_souffle_parity(rules, {**base_facts, "as_of": [["2024-03-01"]]}, ["functional_conflict"])
    assert after["functional_conflict"] == set()


# --- Clingo Minimal Epistemic Cutset Lowering ---


def test_epistemic_cutset_fixture_matches_lowering_and_clingo_solves():
    steps = [
        DerivationStep(
            id="s_ubo_a_cy",
            conclusion="controls(ubo, shell_a)",
            assumptions=("origin:cyprus_registry",),
        ),
        DerivationStep(
            id="s_ubo_a_uk",
            conclusion="controls(ubo, shell_a)",
            assumptions=("origin:uk_companies_house",),
        ),
        DerivationStep(
            id="s_a_vendor_merge",
            conclusion="controls(shell_a, vendor)",
            assumptions=("merge:shell_a=shell_a_ltd", "origin:ofac_sdn"),
        ),
        DerivationStep(
            id="s_trans_exposure",
            conclusion="sanctions_exposed(vendor)",
            premises=("controls(ubo, shell_a)", "controls(shell_a, vendor)"),
        ),
        DerivationStep(
            id="s_alt_exposure",
            conclusion="sanctions_exposed(vendor)",
            premises=("alt_chain(vendor)",),
            assumptions=("origin:eu_sanctions",),
        ),
        DerivationStep(
            id="s_alt_chain",
            conclusion="alt_chain(vendor)",
            assumptions=("merge:shell_a=shell_a_ltd", "origin:sec_10k"),
        ),
    ]
    lowered = lower_epistemic_cutset("kg_epistemic_cutset", "sanctions_exposed(vendor)", steps)
    assert lowered == load_model("epistemic_cutset.json")

    receipt = optimize.run(lowered)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["result"] == {
        "picked": ["merge:shell_a=shell_a_ltd"],
        "optimal": True,
        "method": "exact",
        "uncuttable": [],
    }
    assert catalog.check_file(KG_MODELS / "epistemic_cutset.json")["result"] == receipt["result"]


def test_epistemic_cutset_multi_hop_and_or_with_origins_and_merges():
    # Two independent paths share a collapsed wire origin (origin:wire_root) while a third path
    # uses a distinct origin and entity merge, so minimal cutset has size 2.
    steps = [
        DerivationStep(id="s1", conclusion="fact_a", premises=("origin:wire_root",)),
        DerivationStep(id="s2", conclusion="fact_a", premises=("origin:wire_root", "origin:redundant_reprint")),
        DerivationStep(id="s3", conclusion="fact_b", premises=("origin:filing_1", "merge:e1=e2")),
        DerivationStep(id="s4", conclusion="target", premises=("fact_a", "fact_b")),
        DerivationStep(id="s5", conclusion="target", premises=("origin:wire_root", "origin:filing_2")),
        DerivationStep(id="s6", conclusion="target", premises=("origin:filing_3", "merge:e3=e4")),
    ]
    origins = ("origin:wire_root", "origin:redundant_reprint", "origin:filing_1", "origin:filing_2", "origin:filing_3")
    merges = ("merge:e1=e2", "merge:e3=e4")

    supports = minimal_support_sets("target", steps, origins=origins, entity_merges=merges)
    # s2 is subsumed by s1, so origin:redundant_reprint is pruned away.
    assert supports == [
        ["merge:e3=e4", "origin:filing_3"],
        ["origin:filing_2", "origin:wire_root"],
        ["merge:e1=e2", "origin:filing_1", "origin:wire_root"],
    ]

    receipt = solve_epistemic_cutset("wire_and_merge", "target", steps, origins=origins, entity_merges=merges)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["result"]["optimal"] is True
    assert receipt["result"]["method"] == "exact"
    assert receipt["result"]["picked"] == ["merge:e3=e4", "origin:wire_root"]
    # Verify every minimal support set is hit and no single assumption hits all three.
    picked = set(receipt["result"]["picked"])
    assert all(picked & set(path) for path in supports)
    for element in picked:
        assert not all((picked - {element}) & set(path) for path in supports)


def test_epistemic_cutset_exact_clingo_beats_greedy():
    # Classic hitting-set instance where greedy picks origin:z (count 2, lex-largest) -> size 3,
    # while Clingo exact finds ["origin:a", "origin:b"] -> size 2.
    steps = [
        DerivationStep(id="p1", conclusion="target", assumptions=("origin:z", "origin:a")),
        DerivationStep(id="p2", conclusion="target", assumptions=("origin:z", "origin:b")),
        DerivationStep(id="p3", conclusion="target", assumptions=("origin:a", "origin:c")),
        DerivationStep(id="p4", conclusion="target", assumptions=("origin:b", "origin:d")),
    ]
    exact = solve_epistemic_cutset("exact_vs_greedy", "target", steps)
    assert exact["status"] == "VERIFIED_BOUNDED"
    assert exact["result"]["picked"] == ["origin:a", "origin:b"]
    assert exact["result"]["optimal"] is True

    greedy = solve_epistemic_cutset("exact_vs_greedy", "target", steps, exact_limit=1)
    assert greedy["status"] == "UNKNOWN_OR_TIMEOUT"
    assert greedy["result"]["method"] == "greedy"
    assert greedy["result"]["optimal"] is False
    assert len(greedy["result"]["picked"]) == 3


def test_epistemic_cutset_cyclic_derivation_terminates_cleanly():
    steps = [
        # Live cycle grounded by origin:base_1 and origin:base_2
        DerivationStep(id="c1", conclusion="n1", premises=("n2",), assumptions=("origin:cycle_edge",)),
        DerivationStep(id="c2", conclusion="n2", premises=("n1",)),
        DerivationStep(id="b1", conclusion="n1", assumptions=("origin:base_1",)),
        DerivationStep(id="b2", conclusion="n2", assumptions=("origin:base_2",)),
        # Unreachable isolated cycle
        DerivationStep(id="u1", conclusion="dead_a", premises=("dead_b",)),
        DerivationStep(id="u2", conclusion="dead_b", premises=("dead_a",)),
    ]
    assert minimal_support_sets("n2", steps) == [["origin:base_1"], ["origin:base_2"]]
    assert minimal_support_sets("dead_a", steps) == []
    receipt = solve_epistemic_cutset("cyclic_dag", "n2", steps)
    assert receipt["status"] == "VERIFIED_BOUNDED"
    assert receipt["result"]["picked"] == ["origin:base_1", "origin:base_2"]


def test_epistemic_cutset_uncuttable_axiom_and_unprovable_target():
    uncuttable_steps = [
        DerivationStep(id="s1", conclusion="target", premises=("statute_axiom",)),
        DerivationStep(id="s2", conclusion="target", assumptions=("origin:o1",)),
    ]
    uncuttable = solve_epistemic_cutset("with_axiom", "target", uncuttable_steps, axioms=("statute_axiom",))
    assert uncuttable["status"] == "REFUTED"
    assert uncuttable["result"]["uncuttable"] == ["derivation_0001"]
    assert uncuttable["result"]["picked"] == []

    unprovable = solve_epistemic_cutset("unreachable", "missing_target", uncuttable_steps, axioms=("statute_axiom",))
    assert unprovable["status"] == "VERIFIED_BOUNDED"
    assert unprovable["result"] == {"picked": [], "optimal": True, "method": "trivial", "uncuttable": []}


def test_lower_derivation_dag_dict_and_validation_errors():
    problem = lower_derivation_dag(
        {
            "name": "dict_dag",
            "target": "conclusion",
            "origins": ["origin:o1"],
            "entity_merges": ["merge:m1"],
            "steps": [
                {"id": "s1", "conclusion": "mid", "premises": ["origin:o1"]},
                {"id": "s2", "conclusion": "conclusion", "premises": ["mid", "merge:m1"]},
            ],
        }
    )
    assert problem["paths"] == [{"id": "derivation_0001", "elements": ["merge:m1", "origin:o1"]}]
    assert optimize.run(problem)["result"]["picked"] == ["merge:m1"]

    with pytest.raises(LogosError, match="duplicate derivation step id"):
        lower_epistemic_cutset(
            "dup",
            "t",
            [DerivationStep(id="s1", conclusion="t"), DerivationStep(id="s1", conclusion="t")],
        )

    with pytest.raises(LogosError, match="axioms cannot also be removable"):
        lower_epistemic_cutset("overlap", "t", [], origins=("o1",), axioms=("o1",))

    with pytest.raises(LogosError, match="more than 1 minimal derivation paths"):
        lower_epistemic_cutset(
            "too_many",
            "t",
            [
                DerivationStep(id="s1", conclusion="t", assumptions=("origin:o1",)),
                DerivationStep(id="s2", conclusion="t", assumptions=("origin:o2",)),
            ],
            max_paths=1,
        )


@pytest.mark.tool("souffle")
def test_cli_runs_kg_models(capsys):
    assert cli.main(["check-datalog", str(KG_MODELS / "effective_control.json"), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "VERIFIED_BOUNDED"
    assert cli.main(["check-datalog", str(KG_MODELS / "bitemporal_conflict.json"), "--json"]) == 0
    assert json.loads(capsys.readouterr().out)["status"] == "VERIFIED_BOUNDED"
    assert cli.main(["solve-opt", str(KG_MODELS / "epistemic_cutset.json"), "--json"]) == 0
    out = json.loads(capsys.readouterr().out)
    assert out["status"] == "VERIFIED_BOUNDED"
    assert out["result"]["picked"] == ["merge:shell_a=shell_a_ltd"]
