import json
import os
import shutil
from pathlib import Path

import pytest

from logos import toolchain

ROOT = Path(__file__).parents[1]
UPSTREAM = Path(__file__).parent / "fixtures/upstream"


@pytest.fixture
def edited(tmp_path):
    """edited(source, {file: [(old, new), ...]}): a copy with changes; one that no longer fits is an error."""
    def make(source, edits):
        target = tmp_path / "edited"
        shutil.copytree(source, target)
        for name, pairs in edits.items():
            text = (target / name).read_text()
            for old, new in pairs:
                assert old in text, f"{name} no longer contains {old!r}"
                text = text.replace(old, new, 1)
            (target / name).write_text(text)
        return target
    return make


@pytest.fixture
def checkout():
    """A checkout of another repository, from LOGOS_CHECKOUTS (a directory that holds them)."""
    def find(name):
        path = Path(os.environ.get("LOGOS_CHECKOUTS", ROOT.parent)) / name
        if "LOGOS_CHECKOUTS" not in os.environ or not path.is_dir():
            pytest.skip(f"set LOGOS_CHECKOUTS to a directory with {name}")
        return path
    return find


def fixture(name):
    return json.loads((ROOT / "tests/fixtures" / name).read_text())


def claims(receipt):
    return {c["name"]: c["status"] for c in receipt["claims"]}


def pytest_collection_modifyitems(items):
    for item in items:
        for mark in item.iter_markers("tool"):
            missing = [t for t in mark.args if not toolchain.available(t)]
            if missing:  # never skipped: without its solver nothing here says anything
                pytest.exit(f"{', '.join(missing)} not installed: run `logos toolchain install`", 1)
