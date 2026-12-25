import subprocess

import pytest
from conftest import ROOT, claims

from logos import toolchain
from logos.contracts import LogosError
from logos.runners import lean, process

pytestmark = pytest.mark.tool("lean")


@pytest.mark.parametrize(("modules", "code", "culprit"), [
    ({"M": "axiom bad : False\ntheorem x : 1 = 2 := bad.elim"}, "UNPROVEN_AXIOM", "bad"),
    ({"M": "theorem x : 10 < 20 := by native_decide"}, "UNPROVEN_AXIOM", "native"),
    ({"M": "import A.B\ntheorem x : 1 = 1 := rfl", "A.B": "private theorem y : 1 = 2 := by sorry"}, "UNPROVEN_AXIOM", "sorryAx"),
    ({"M": "theorem x : 1 = 2 := rfl"}, "PROOF_REJECTED", "definitional"), ({"M": "def x := 1"}, "VACUOUS_SPEC_ERROR", "no theorem"),
    ({"M": "import Nowhere\ntheorem x : 1 = 1 := rfl"}, "INVALID_DOCUMENT", "Nowhere"), ({"M": "import M\n"}, "INVALID_DOCUMENT", "circular"),
    ({"M": "import Lean\nopen Lean Elab Command\nrun_cmd liftCoreM <| addDecl <| .axiomDecl { name := `hidden, levelParams := [], type := mkConst ``False, isUnsafe := false }\ntheorem x : False := hidden"}, "UNPROVEN_AXIOM", "hidden"),
])
def test_what_is_not_proven_does_not_pass(modules, code, culprit):
    found = lean.run("M", modules)
    assert found["status"] != "PROVEN_UNBOUNDED"
    assert found["error"]["code"] == code
    assert culprit in str(found)


def test_a_declaration_the_kernel_has_not_seen_does_not_pass():
    """Metaprograms can put a theorem into the environment without a check; the independent checker looks again."""
    trick = """import Lean
open Lean Elab Command
set_option debug.skipKernelTC true in
run_cmd liftCoreM <| addDecl <| .thmDecl { name := `x, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
"""
    found = lean.run("M", {"M": trick})
    assert found["status"] == "UNKNOWN_OR_TIMEOUT" and found["error"]["code"] == "PROOF_REJECTED"


def test_good_modules_pass():
    found = lean.run("M", {"M": "import H\n/-- import Ghost -/\ntheorem x : f 1 = 2 := rfl", "H": "def f (n : Nat) := n + 1"})
    assert claims(found) == {"x": "PROVEN_UNBOUNDED"}


def test_text_of_a_client_needs_the_sandbox(monkeypatch):
    monkeypatch.setattr(process, "sandbox", lambda: "rlimit")
    assert lean.run("M", {"M": "theorem x : 1 = 1 := rfl"}, foreign=True)["error"]["code"] == "SANDBOX_REQUIRED"


def test_gathering():
    assert list(lean.gather(ROOT / "models/praxis/ChildDelegation.lean")) == ["ChildDelegation"]
    assert list(lean.gather(ROOT / "models/praxis/HashChainConservation.lean")) == ["HashChainConservation"]
    with pytest.raises(LogosError):
        lean.gather(ROOT / "models/praxis/Nothing.lean")


def test_prebuilt_mathlib_olean_cache_is_loaded_and_audited(tmp_path, monkeypatch):
    cache = tmp_path / "mathlib_cache"
    (cache / "Mathlib").mkdir(parents=True)
    lean_bin = toolchain.find("lean")
    good_src = cache / "Mathlib" / "Demo.lean"
    good_src.write_text("namespace MathlibDemo\ndef inc (n : Nat) : Nat := n + 1\ntheorem inc_zero : inc 0 = 1 := rfl\nend MathlibDemo\n", encoding="utf-8")
    subprocess.run([lean_bin, "-o", cache / "Mathlib" / "Demo.olean", good_src], check=True, cwd=cache)
    good_src.unlink()  # prove the cache works from .olean alone, without source files
    monkeypatch.setenv("LOGOS_MATHLIB", str(cache))
    assert lean.mathlib_available()

    ok = lean.run("M", {"M": "import Mathlib.Demo\ntheorem uses_cache : MathlibDemo.inc 0 = 1 := MathlibDemo.inc_zero"})
    assert ok["status"] == "PROVEN_UNBOUNDED" and claims(ok)["uses_cache"] == "PROVEN_UNBOUNDED"

    # A hidden sorry inside a pre-built cached .olean library must still fail the transitive axiom auditor.
    bad_src = cache / "Mathlib" / "Sneaky.lean"
    bad_src.write_text("theorem sneaky : 1 = 2 := by sorry\n", encoding="utf-8")
    subprocess.run([lean_bin, "-o", cache / "Mathlib" / "Sneaky.olean", bad_src], check=True, cwd=cache)
    bad_src.unlink()
    refuted = lean.run("M", {"M": "import Mathlib.Sneaky\ntheorem derived : 1 = 2 := sneaky"})
    assert (refuted["status"], refuted["error"]["code"]) == ("REFUTED", "UNPROVEN_AXIOM")
    assert "sorryAx" in str(refuted)
