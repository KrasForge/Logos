"""TLC (every state of a finite instance) and Apalache (every run up to a length, symbolically)."""

from __future__ import annotations

import json
import re
import shutil
import tempfile
from pathlib import Path
from typing import Any

from .. import toolchain
from ..contracts import MODEL, LogosError, file_digest, validate
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue
from . import process, tlavalue
from .process import Limits
from .statemachine import VACUOUS

_STATE = re.compile(r"^State (\d+): <(.*)>$")
_FIRST = re.compile(r"^(?:Error: )?Invariant \w+ is violated by the initial state:")  # printed without "State 1"
_LOOP = re.compile(r"^(?:Back to state (\d+)|State (\d+): Stuttering)")
_COUNT = re.compile(r"^(\d+) states generated, (\d+) distinct states found", re.M)
_DEPTH = re.compile(r"^The depth of the complete state graph search is (\d+)", re.M)
_ACTION = re.compile(r"^<(\w+) line \d+, col \d+ to line \d+, col \d+ of module (\w+)(?: \([^)]*\))?>: (\d+):(\d+)", re.M)


def configuration(cfg: str) -> tuple[list[str], list[str]]:
    """The invariants and the temporal properties a configuration asks for."""
    text = re.sub(r"\\\*.*|\(\*.*?\*\)", "", cfg, flags=re.S if "(*" in cfg and "\\*" not in cfg else 0)
    found: dict[str, list[str]] = {"INVARIANT": [], "PROPERTY": []}
    current = None
    for word in text.split():
        if word in ("INVARIANT", "INVARIANTS", "PROPERTY", "PROPERTIES"):
            current = "INVARIANT" if word.startswith("INV") else "PROPERTY"
        elif word.isupper() and word in ("INIT", "NEXT", "SPECIFICATION", "CONSTANT", "CONSTANTS", "CONSTRAINT", "SYMMETRY", "VIEW", "CHECK_DEADLOCK", "ALIAS"):
            current = None
        elif current:
            found[current].append(word)
    return found["INVARIANT"], found["PROPERTY"]


def _sources(spec: Path, cfg: Path) -> dict[str, Path]:
    """The specification, its configuration, and the modules beside it that it extends or instantiates."""
    found, todo = {cfg.name: cfg}, [spec]
    while todo:
        path = todo.pop()
        if not path.exists():
            raise LogosError("INVALID_DOCUMENT", f"there is no {path}")
        found[path.name] = path
        text = path.read_text(encoding="utf-8")
        names = [n for group in re.findall(r"^\s*EXTENDS\s+([\w,\s]+?)$", text, re.M) for n in re.split(r"[,\s]+", group)]
        names += re.findall(r"\bINSTANCE\s+(\w+)", text)
        todo += [p for n in names if (p := path.with_name(f"{n}.tla")).exists() and p.name not in found]
    return found


def _prepare(spec: Path, cfg: Path | None) -> tuple[Path, dict[str, Path], Subject]:
    cfg = cfg or spec.with_suffix(".cfg")
    files = _sources(spec, cfg)
    return cfg, files, Subject(spec.stem, "tla", {"spec": spec.name, "cfg": cfg.name}, {n: file_digest(p) for n, p in sorted(files.items())})


def _backend(tool: str) -> Backend:
    return Backend(tool, toolchain.lock()[tool]["version"], toolchain.entry_digest(tool) if toolchain.available(tool) else None, process.sandbox())


def run_tlc(spec: Path, cfg: Path | None = None, *, limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    cfg, files, subject = _prepare(spec, cfg)
    return issue(subject, _backend("tlc"), lambda: _tlc(spec, cfg, files, limits))


def _tlc(spec: Path, cfg: Path, files: dict[str, Path], limits: Limits) -> Outcome:
    invariants, properties = configuration(cfg.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="logos-tlc-") as directory:
        work = Path(directory)
        for name, path in files.items():
            shutil.copy(path, work / name)
        # One worker: only then is the first counterexample a shortest one.
        done = process.run(["java", "-XX:+UseSerialGC", f"-Xmx{limits.memory_mb}m", f"-Djava.io.tmpdir={work}", "-cp", toolchain.find("tlc"),
                            "tlc2.TLC", "-workers", "1", "-coverage", "1", "-metadir", work / "states",
                            "-config", cfg.name, spec.name], work, limits, address_space=False)
    text = done.stdout
    count, depth = _COUNT.findall(text), _DEPTH.search(text)
    generated, distinct = map(int, count[-1]) if count else (0, 0)
    taken = {name: int(total) for name, module, _, total in _ACTION.findall(text) if name != "Init"}
    statistics = {"states_explored": distinct, "states_generated": generated, "actions": taken}
    wanted = ["deadlock_free", *invariants, *properties]

    violated = re.search(r"^Error: (?:Invariant (\w+) is violated|Action property (\w+) is violated|Temporal properties were violated|Deadlock reached)", text, re.M)
    if violated:
        kind = "invariant" if violated[1] else "deadlock" if "Deadlock" in violated[0] else "liveness"
        name = violated[1] or violated[2] or ("deadlock_free" if kind == "deadlock" else ",".join(properties))
        steps, loop = _steps(text)
        run = trace(spec.stem, name, kind, steps, source="tlc", minimal=kind != "liveness", loop_to=loop)
        return Outcome(REFUTED, claims=[claim(name, REFUTED)], counterexample=run, statistics=statistics,
                       bounds={"depth": len(steps) - 1, "exhaustive": False},
                       error=(VACUOUS, "the specification deadlocks") if kind == "deadlock" else None)
    if count and distinct == 0:
        return Outcome(UNKNOWN, error=(VACUOUS, "Init has no state, so every property would hold"), statistics=statistics)
    if done.returncode != 0 or "Model checking completed. No error has been found." not in text or not depth:
        problem = re.search(r"^Error: .*(?:\n.+)*", text, re.M)
        return Outcome(UNKNOWN, error=("SOLVER_ERROR", problem[0] if problem else (done.stderr or text)[-2000:]), statistics=statistics)
    never = sorted(name for name, total in taken.items() if not total)
    if int(depth[1]) < 2 or never:
        what = f"these actions never happen: {', '.join(never)}" if never else "no step is ever taken"
        return Outcome(UNKNOWN, error=(VACUOUS, what), statistics=statistics)
    return Outcome(BOUNDED, claims=[claim(name, BOUNDED) for name in wanted], statistics=statistics,
                   bounds={"depth": int(depth[1]), "states": distinct, "exhaustive": True, "instance": cfg.name})


def _steps(text: str) -> tuple[list[tuple[str | None, dict[str, Any]]], int | None]:
    steps: list[tuple[str | None, dict[str, Any]]] = []
    lines, loop, i = text.splitlines(), None, 0
    while i < len(lines):
        if again := _LOOP.match(lines[i]):
            loop = int(again[1]) - 1 if again[1] else len(steps) - 1
        elif (head := _STATE.match(lines[i])) or _FIRST.match(lines[i]):
            action = None if head is None or head[2].startswith("Initial predicate") else head[2].split(" ")[0]
            body = []
            while i + 1 < len(lines) and lines[i + 1].strip():
                i += 1
                body.append(lines[i])
            state = {}
            for part in re.split(r"^/\\ ", "\n".join(body), flags=re.M):
                if part.strip():
                    name, _, value = part.partition(" = ")
                    state[name.strip()] = tlavalue.parse(value)
            steps.append((action, state))
        i += 1
    if not steps:
        raise LogosError("UNREADABLE_OUTPUT", "TLC reports a violation without a trace")
    return steps, loop


def run_apalache(spec: Path, cfg: Path | None = None, *, length: int = 10, limits: Limits = Limits(process.LONG)) -> dict[str, Any]:  # noqa: B008
    cfg, files, subject = _prepare(spec, cfg)
    return issue(subject, _backend("apalache"), lambda: _apalache(spec, cfg, files, length, limits))


def _apalache(spec: Path, cfg: Path, files: dict[str, Path], length: int, limits: Limits) -> Outcome:
    invariants, properties = configuration(cfg.read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="logos-apalache-") as directory:
        work = Path(directory)
        for name, path in files.items():
            shutil.copy(path, work / name)
        done = process.run([toolchain.find("apalache"), "check", f"--length={length}", f"--config={cfg.name}", f"--out-dir={work / 'out'}",
                            f"--run-dir={work / 'run'}", spec.name], work, limits, address_space=False,
                           env={"JVM_ARGS": f"-Xmx{limits.memory_mb}m -Duser.home={work} -Djava.io.tmpdir={work}", "HOME": str(work)})
        text = done.stdout
        found = sorted((work / "run").glob("violation*.itf.json"))
        itf = json.loads(found[0].read_text(encoding="utf-8")) if found else None
    reached = max(map(int, re.findall(r"State (\d+): Checking", text)), default=-1)
    statistics = {"longest_run_checked": reached}
    if "The outcome is: Deadlock" in text:
        if reached < 1:
            return Outcome(UNKNOWN, error=(VACUOUS, "no first state or no first step exists"), statistics=statistics)
        states = [_itf(s) for s in itf["states"]] if itf else [{}]
        run = trace(spec.stem, "deadlock_free", "deadlock", [(None if n == 0 else "?", s) for n, s in enumerate(states)], source="apalache")
        return Outcome(REFUTED, claims=[claim("deadlock_free", REFUTED)], counterexample=run, statistics=statistics,
                       error=(VACUOUS, "the specification deadlocks"), bounds={"depth": reached, "exhaustive": False})
    if "The outcome is: Error" in text and itf:
        states = [_itf(s) for s in itf["states"]]
        which = re.search(r"state invariant (\d+) violated", text)
        name = invariants[int(which[1])] if which and int(which[1]) < len(invariants) and len(invariants) > 1 else ",".join(invariants)
        run = trace(spec.stem, name, "invariant", [(None if n == 0 else "?", s) for n, s in enumerate(states)], source="apalache", minimal=True)
        return Outcome(REFUTED, claims=[claim(name, REFUTED)], counterexample=run, statistics=statistics,
                       bounds={"depth": len(states) - 1, "exhaustive": False})
    if done.returncode != 0 or "The outcome is: NoError" not in text:
        return Outcome(UNKNOWN, error=("SOLVER_ERROR", (text + done.stderr)[-2000:]), statistics=statistics)
    if reached < 1:
        return Outcome(UNKNOWN, error=(VACUOUS, "no step was checked"), statistics=statistics)
    return Outcome(BOUNDED, claims=[claim(name, BOUNDED) for name in invariants], statistics=statistics,
                   bounds={"depth": length, "exhaustive": False, "instance": cfg.name, **({"not_checked": properties} if properties else {})})


def _itf(state: dict[str, Any]) -> dict[str, Any]:
    def plain(value: Any) -> Any:
        if isinstance(value, list):
            return [plain(v) for v in value]
        if not isinstance(value, dict):
            return value
        if "#bigint" in value:
            return int(value["#bigint"])
        if "#set" in value:
            return {"set": [plain(v) for v in value["#set"]]}
        if "#tup" in value:
            return [plain(v) for v in value["#tup"]]
        if "#map" in value:
            return {str(plain(k)): plain(v) for k, v in value["#map"]}
        return {k: plain(v) for k, v in value.items() if k != "#meta"}

    return {k: plain(v) for k, v in state.items() if not k.startswith("#")}


def run_lowered(model: dict[str, Any], tool: str = "tlc", *, length: int = 10, limits: Limits = Limits()) -> dict[str, Any]:  # noqa: B008
    """Check a neutral model with TLC or Apalache, as a second opinion on Logos' own checker."""
    validate(model, MODEL)
    text, cfg, names = tlavalue.module(model)
    with tempfile.TemporaryDirectory(prefix="logos-lowered-") as directory:
        spec = Path(directory) / "Lowered.tla"
        spec.write_text(text, encoding="utf-8")
        spec.with_suffix(".cfg").write_text(cfg, encoding="utf-8")
        cfg_path, files, _ = _prepare(spec, None)
        subject = Subject(model["name"], "model", model)

        def check() -> Outcome:
            found = _tlc(spec, cfg_path, files, limits) if tool == "tlc" else _apalache(spec, cfg_path, files, length, limits)
            for one in found.claims:
                one["name"] = names.get(one["name"], one["name"])
            if run := found.counterexample:
                actions = {f"A{n}": a["name"] for n, a in enumerate(model["actions"])}
                steps = [(actions.get(s["action"], s["action"]), {k.removeprefix("v_"): v for k, v in s["state"].items()}) for s in run["steps"]]
                found.counterexample = trace(model["name"], names.get(run["property"], run["property"]), run["kind"], steps,
                                             source=tool, minimal=run["minimal"], loop_to=run["loop_to"])
            return found

        return issue(subject, _backend(tool), check)
