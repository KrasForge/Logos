"""ADR-0023, CAREER-ARCH-001: no browser driver without the submit lock, and a profile nobody can loosen."""

from __future__ import annotations

import csv
import shutil
import subprocess
from pathlib import Path

import pytest

from logos.kernel import check_arch, check_arch_all_repos

LOCKED = "from techne.browser_cell.submit_lock import SubmitLock\n"
PROFILE = """tools = ["invoke_capability"]
scopes = ["browser/observe_form"]
[phases]
stage = ["browser/fill_fields"]
[inputs.forbid_workspace_exec_shell]
default = true
choices = [true]
[inputs.local_only_parquet]
default = true
choices = [true]
"""


def found(tmp_path: Path, driver: str = LOCKED, profile: str = PROFILE) -> list[str]:
    techne = tmp_path / "Techne"
    (techne / "src/techne/browser_cell/drivers").mkdir(parents=True)
    (techne / "profiles").mkdir()
    (techne / "src/techne/browser_cell/drivers/lever.py").write_text(driver)
    (techne / "profiles/career-browser.toml").write_text(profile)
    empty = tmp_path / "empty"
    empty.mkdir()
    verdict = check_arch_all_repos(repo_overrides={"Techne": techne, "Modulo": empty, "Praxis": empty, "Chora": empty}, workspace_root=empty)
    return [v["message"] for v in verdict["violations"] if v["rule_id"] == "CAREER-ARCH-001"]


def test_a_locked_cell_is_clean(tmp_path):
    assert found(tmp_path) == []


@pytest.mark.parametrize(
    "driver",
    ["import json\n", "if True:\n    " + LOCKED, "try:\n    " + LOCKED + "except ImportError:\n    SubmitLock = None\n", "def f():\n    " + LOCKED, "# " + LOCKED],
)
def test_a_driver_that_may_run_without_the_lock_is_refused(tmp_path, driver):
    assert found(tmp_path, driver) == ["browser driver does not import the submit lock unconditionally"]


@pytest.mark.parametrize(
    ("old", "new", "message"),
    [
        ("choices = [true]\n[inputs.local", "choices = [true, false]\n[inputs.local", "career-browser profile does not lock to true: forbid_workspace_exec_shell"),
        ("local_only_parquet", "something_else", "career-browser profile does not lock to true: local_only_parquet"),
        ('"browser/observe_form"', '"browser/shell"', "career-browser profile grants a shell: browser/shell"),
        ('tools = ["invoke_capability"]\n', "", "career-browser profile grants a shell: workspace_exec"),
        ('["invoke_capability"]', '["workspace_exec"]', "career-browser profile grants a shell: workspace_exec"),
        ('"browser/fill_fields"', '"tools/bash"', "career-browser profile grants a shell: tools/bash"),
    ],
)
def test_a_loosened_profile_is_refused(tmp_path, old, new, message):
    assert found(tmp_path, profile=PROFILE.replace(old, new)) == [message]


def test_the_agent_that_sends_has_the_same_locks(tmp_path):
    assert found(tmp_path) == []
    sender = tmp_path / "Techne/profiles/career-sender.toml"
    sender.write_text(PROFILE.replace('"browser/fill_fields"', '"tools/bash"'))
    verdict = check_arch_all_repos(repo_overrides={"Techne": tmp_path / "Techne", **{n: tmp_path / "empty" for n in ("Modulo", "Praxis", "Chora")}},
                                   workspace_root=tmp_path / "empty")
    assert [(v["file"], v["message"]) for v in verdict["violations"] if v["rule_id"] == "CAREER-ARCH-001"] == [
        ("profiles/career-sender.toml", "career-browser profile grants a shell: tools/bash")]


def test_souffle_says_the_same(tmp_path):
    souffle = shutil.which("souffle")
    if souffle is None:
        pytest.skip("Soufflé is not installed")
    facts = {
        "browser_driver_unit": [["a.py"], ["b.py"]],
        "browser_driver_lock": [["a.py"]],
        "career_browser_profile": [["p.toml"]],
        "career_browser_locked": [["p.toml", "local_only_parquet"]],
        "career_browser_shell_scope": [["p.toml", "tools/bash"]],
    }
    pack = Path(__file__).parent.parent / "packs/arch_aristoteles_v1.dl"
    names = [n.strip() for line in pack.read_text().splitlines() if line.startswith(".input") for n in line[6:].split(",")]
    for name in names:
        with (tmp_path / f"{name}.facts").open("w", newline="") as out:
            csv.writer(out, delimiter="\t", lineterminator="\n").writerows(facts.get(name, []))
    subprocess.run([souffle, "-F", str(tmp_path), "-D", str(tmp_path), str(pack)], check=True, timeout=60)
    rows = [line.split("\t") for line in (tmp_path / "arch_violation.csv").read_text().splitlines()]
    ours = check_arch("arch_aristoteles_v1", facts, use_aot=False)["violations"]
    assert sorted((r[0], r[2], r[4]) for r in rows) == sorted((v["rule_id"], v["file"], v["message"]) for v in ours)
    assert len(ours) == 3
