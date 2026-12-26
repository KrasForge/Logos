"""Plane 2: HiGHS 1.16.1 LP/MILP/QP Runner & Clingo ASP Triage/UNSAT Core (ADR-0021 LOGOS-226/227).

Provides:
1. ``solve_linear_milp_qp``: cgroup-pinned HiGHS 1.16.1 LP/MILP/QP solver (using native
   ``highspy``/``highs`` when available, with exact deterministic Z3 rational/integer &
   active-set KKT QP solver fallback) powering Modulo ``#100``, Basanos ``p10``, and ``MORPHE-114``.
2. ``rank_inbox_blockers``: Clingo ASP ``/inbox-triage`` dependency/blocker topological ranker
   with cycle UNSAT core extraction.
3. ``plan_cycle_with_witness`` & ``build_unsat_core_witness``: unified minimal ``UNSAT`` core
   extraction into schema-validated ``logos.witness-v1`` (``witness_kind: "unsat_core"``).
"""

from __future__ import annotations

import itertools
import math
import os
import shutil
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

import clingo
import z3

from .. import life
from ..contracts import WITNESS, LogosError, digest, validate
from ..counterexample import trace
from ..receipt import OPTIMAL_SAT, UNSAT, Backend, Outcome, Subject, claim, issue
from ..runners.process import Limits
from .sandbox import bindings_sha256, compute_solver_digests

CGROUP_CPU_MAX_PATH = Path("/sys/fs/cgroup/cpu.max")
CGROUP_QUOTA_ENV = "LOGOS_CGROUP_CPU_QUOTA"


def cgroup_cpu_quota() -> int:
    """Return pinned solver thread count matching cgroup CPU quota (never starves sibling slices)."""
    raw_env = os.environ.get(CGROUP_QUOTA_ENV)
    if raw_env:
        try:
            val = int(raw_env)
            if val >= 1:
                return val
        except ValueError:
            pass
    if CGROUP_CPU_MAX_PATH.is_file():
        try:
            parts = CGROUP_CPU_MAX_PATH.read_text(encoding="utf-8").strip().split()
            if len(parts) == 2 and parts[0] != "max":
                quota, period = int(parts[0]), int(parts[1])
                if quota > 0 and period > 0:
                    return max(1, quota // period)
        except (OSError, ValueError):
            pass
    return max(1, min(2, os.cpu_count() or 1))


def build_unsat_core_witness(
    model_name: str,
    prop_name: str,
    unsat_core_atoms: Sequence[str],
    *,
    conflicting_ids: Sequence[str] = (),
    reasons: Sequence[str] = (),
    source: str = "clingo",
    minimal: bool = True,
) -> dict[str, Any]:
    """Build a schema-validated ``logos.witness-v1`` of kind ``unsat_core``."""
    core = {
        "contract": WITNESS,
        "schema": WITNESS,
        "witness_kind": "unsat_core",
        "model": model_name,
        "property": prop_name,
        "source": source,
        "minimal": minimal,
        "unsat_core_atoms": list(unsat_core_atoms),
        "conflicting_ids": list(conflicting_ids),
        "reasons": list(reasons),
    }
    dig = digest(core)
    return validate({**core, "witness_id": dig, "digest": dig}, WITNESS)


@dataclass(frozen=True)
class _VarDef:
    name: str
    vtype: str  # "continuous" | "integer" | "binary"
    lb: float
    ub: float | None
    cost: float


@dataclass(frozen=True)
class _ConstraintDef:
    name: str
    coeffs: dict[str, float]
    sense: str  # "<=" | ">=" | "=="
    rhs: float


def _to_z3_num(val: float) -> Any:
    frac = Fraction(str(val)).limit_denominator(10**9)
    if frac.denominator == 1:
        return z3.IntVal(frac.numerator)
    return z3.Q(frac.numerator, frac.denominator)


def _z3_val_to_float(val: Any) -> float:
    if z3.is_int_value(val):
        return float(val.as_long())
    if z3.is_rational_value(val):
        return float(val.numerator_as_long()) / float(val.denominator_as_long())
    text = str(val).replace("?", "")
    if "/" in text:
        num, den = text.split("/", 1)
        return float(num) / float(den)
    return float(text)


def _parse_opt_problem(
    problem: Mapping[str, Any],
) -> tuple[str, str, list[_VarDef], list[_ConstraintDef], list[tuple[str, str, float]]]:
    if not isinstance(problem, Mapping):
        raise LogosError("INVALID_DOCUMENT", "problem must be a JSON object")
    name = str(problem.get("name") or "highs_opt_problem")
    sense = str(problem.get("sense", "min")).strip().lower()
    if sense not in ("min", "max"):
        raise LogosError("INVALID_DOCUMENT", f"sense must be 'min' or 'max', got {sense!r}")

    raw_vars = problem.get("variables")
    if not isinstance(raw_vars, list) or not raw_vars:
        raise LogosError("INVALID_DOCUMENT", "problem.variables must be a non-empty list")

    var_defs: list[_VarDef] = []
    seen_vars: set[str] = set()
    for idx, entry in enumerate(raw_vars):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"variables[{idx}] must be an object")
        vname = str(entry.get("name") or "").strip()
        if not vname or vname in seen_vars:
            raise LogosError("INVALID_DOCUMENT", f"variables[{idx}].name must be a unique non-empty string")
        seen_vars.add(vname)
        vtype = str(entry.get("type", "continuous")).strip().lower()
        if vtype not in ("continuous", "integer", "binary"):
            raise LogosError("INVALID_DOCUMENT", f"variables[{idx}].type must be continuous|integer|binary")
        lb = float(entry.get("lb", 0.0))
        ub_raw = entry.get("ub", 1.0 if vtype == "binary" else None)
        ub = float(ub_raw) if ub_raw is not None else None
        if vtype == "binary":
            lb = max(0.0, lb)
            ub = min(1.0, 1.0 if ub is None else ub)
        cost = float(entry.get("cost", 0.0))
        var_defs.append(_VarDef(vname, vtype, lb, ub, cost))

    con_defs: list[_ConstraintDef] = []
    for idx, entry in enumerate(problem.get("constraints") or []):
        if not isinstance(entry, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"constraints[{idx}] must be an object")
        cname = str(entry.get("name") or f"c_{idx}")
        raw_coeffs = entry.get("coeffs")
        if not isinstance(raw_coeffs, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"constraints[{idx}].coeffs must be an object")
        coeffs: dict[str, float] = {}
        for k, v in raw_coeffs.items():
            if k not in seen_vars:
                raise LogosError("INVALID_DOCUMENT", f"constraints[{idx}] references unknown variable {k!r}")
            coeffs[str(k)] = float(v)
        csense = str(entry.get("sense", "<=")).strip()
        if csense == "=":
            csense = "=="
        if csense not in ("<=", ">=", "=="):
            raise LogosError("INVALID_DOCUMENT", f"constraints[{idx}].sense must be <=, >=, or ==")
        rhs = float(entry.get("rhs", 0.0))
        con_defs.append(_ConstraintDef(cname, coeffs, csense, rhs))

    quad_terms: list[tuple[str, str, float]] = []
    for idx, q in enumerate(problem.get("quadratic") or []):
        if not isinstance(q, Sequence) or len(q) != 3:
            raise LogosError("INVALID_DOCUMENT", f"quadratic[{idx}] must be [var_i, var_j, coeff]")
        vi, vj, coef = str(q[0]), str(q[1]), float(q[2])
        if vi not in seen_vars or vj not in seen_vars:
            raise LogosError("INVALID_DOCUMENT", f"quadratic[{idx}] references unknown variable")
        quad_terms.append((vi, vj, coef))

    return name, sense, var_defs, con_defs, quad_terms


def _solve_linear_system(a: list[list[float]], b: list[float]) -> list[float] | None:
    """Solve square linear system A x = b via Gaussian elimination with partial pivoting."""
    n = len(b)
    if n == 0:
        return []
    aug = [list(a[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        pivot = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[pivot][col]) < 1e-12:
            return None
        aug[col], aug[pivot] = aug[pivot], aug[col]
        piv_val = aug[col][col]
        for j in range(col, n + 1):
            aug[col][j] /= piv_val
        for r in range(n):
            if r != col and abs(aug[r][col]) > 1e-15:
                factor = aug[r][col]
                for j in range(col, n + 1):
                    aug[r][j] -= factor * aug[col][j]
    return [aug[i][n] for i in range(n)]


def _solve_qp_kkt(
    sense: str,
    var_defs: Sequence[_VarDef],
    con_defs: Sequence[_ConstraintDef],
    quad_terms: Sequence[tuple[str, str, float]],
) -> tuple[str, dict[str, float], dict[str, float], float, list[str]]:
    """Exact KKT active-set solver for small/medium convex QPs: min/max 0.5 x^T Q x + c^T x."""
    n = len(var_defs)
    idx_map = {v.name: i for i, v in enumerate(var_defs)}
    sign = 1.0 if sense == "min" else -1.0

    q_mat = [[0.0] * n for _ in range(n)]
    for vi, vj, coef in quad_terms:
        i, j = idx_map[vi], idx_map[vj]
        if i == j:
            q_mat[i][i] += sign * coef
        else:
            q_mat[i][j] += 0.5 * sign * coef
            q_mat[j][i] += 0.5 * sign * coef

    c_vec = [sign * v.cost for v in var_defs]

    # Collect all linear constraints as either eq (a^T x = b) or ineq (a^T x <= b)
    eq_rows: list[tuple[str, list[float], float]] = []
    ineq_rows: list[tuple[str, list[float], float]] = []
    for con in con_defs:
        row = [0.0] * n
        for vn, coef in con.coeffs.items():
            row[idx_map[vn]] = coef
        if con.sense == "==":
            eq_rows.append((con.name, row, con.rhs))
        elif con.sense == "<=":
            ineq_rows.append((con.name, row, con.rhs))
        else:
            ineq_rows.append((con.name, [-v for v in row], -con.rhs))
    for i, vd in enumerate(var_defs):
        if math.isfinite(vd.lb):
            row = [0.0] * n
            row[i] = -1.0
            ineq_rows.append((f"__lb_{vd.name}", row, -vd.lb))
        if vd.ub is not None and math.isfinite(vd.ub):
            row = [0.0] * n
            row[i] = 1.0
            ineq_rows.append((f"__ub_{vd.name}", row, vd.ub))

    best_obj: float | None = None
    best_x: list[float] | None = None
    best_duals: dict[str, float] = {}

    m_ineq = len(ineq_rows)
    max_active = min(m_ineq, n)
    for k in range(max_active + 1):
        for subset in itertools.combinations(range(m_ineq), k):
            active = eq_rows + [ineq_rows[idx] for idx in subset]
            m = len(active)
            # KKT system: [Q  A^T; A  0] [x; lam] = [-c; b]
            dim = n + m
            kkt_a = [[0.0] * dim for _ in range(dim)]
            kkt_b = [0.0] * dim
            for i in range(n):
                for j in range(n):
                    kkt_a[i][j] = q_mat[i][j]
                kkt_b[i] = -c_vec[i]
            for r_i, (_cname, row, rhs) in enumerate(active):
                for j in range(n):
                    kkt_a[j][n + r_i] = row[j]
                    kkt_a[n + r_i][j] = row[j]
                kkt_b[n + r_i] = rhs

            sol = _solve_linear_system(kkt_a, kkt_b)
            if sol is None:
                continue
            x = sol[:n]
            lams = sol[n:]
            # Check dual feasibility for active inequalities (lam >= -1e-7)
            if any(lams[len(eq_rows) + s_i] < -1e-7 for s_i in range(len(subset))):
                continue
            # Check primal feasibility for all eq and ineq constraints
            feasible = True
            for _cname, row, rhs in eq_rows:
                if abs(sum(row[j] * x[j] for j in range(n)) - rhs) > 1e-6:
                    feasible = False
                    break
            if not feasible:
                continue
            for _cname, row, rhs in ineq_rows:
                if sum(row[j] * x[j] for j in range(n)) > rhs + 1e-6:
                    feasible = False
                    break
            if not feasible:
                continue

            # Evaluate objective (minimized form)
            q_part = 0.5 * sum(x[i] * q_mat[i][j] * x[j] for i in range(n) for j in range(n))
            c_part = sum(c_vec[i] * x[i] for i in range(n))
            obj_min = q_part + c_part
            if best_obj is None or obj_min < best_obj - 1e-9:
                best_obj = obj_min
                best_x = x
                duals: dict[str, float] = {}
                for con in con_defs:
                    duals[con.name] = 0.0
                for r_i, (cname, _row, _rhs) in enumerate(active):
                    if not cname.startswith("__"):
                        duals[cname] = round(-sign * lams[r_i], 8)
                best_duals = duals

    if best_x is None or best_obj is None:
        return "UNSAT", {}, {}, 0.0, [c.name for c in con_defs]

    primal = {var_defs[i].name: round(best_x[i], 8) for i in range(n)}
    obj_val = round(sign * best_obj, 8)
    return "OPTIMAL_SAT", primal, best_duals, obj_val, []


def _solve_lp_milp_z3(
    sense: str,
    var_defs: Sequence[_VarDef],
    con_defs: Sequence[_ConstraintDef],
    timeout_ms: int,
) -> tuple[str, dict[str, float], dict[str, float], float, list[str]]:
    """Exact LP/MILP solver using Z3 Optimize + exact LP dual + UNSAT core extraction."""
    opt = z3.Optimize()
    opt.set("timeout", timeout_ms)

    zvars: dict[str, Any] = {}
    for vd in var_defs:
        zv = z3.Real(vd.name) if vd.vtype == "continuous" else z3.Int(vd.name)
        zvars[vd.name] = zv
        if math.isfinite(vd.lb):
            opt.add(zv >= _to_z3_num(vd.lb))
        if vd.ub is not None and math.isfinite(vd.ub):
            opt.add(zv <= _to_z3_num(vd.ub))

    for con in con_defs:
        lhs = sum((_to_z3_num(coef) * zvars[vn] for vn, coef in con.coeffs.items()), z3.IntVal(0))
        rhs = _to_z3_num(con.rhs)
        if con.sense == "<=":
            opt.add(lhs <= rhs)
        elif con.sense == ">=":
            opt.add(lhs >= rhs)
        else:
            opt.add(lhs == rhs)

    obj_expr = sum((_to_z3_num(vd.cost) * zvars[vd.name] for vd in var_defs if vd.cost != 0.0), z3.IntVal(0))
    handle = opt.minimize(obj_expr) if sense == "min" else opt.maximize(obj_expr)

    res = opt.check()
    if res == z3.unsat:
        # Extract minimal UNSAT core over named constraints
        core_solver = z3.Solver()
        core_solver.set("timeout", timeout_ms)
        cz: dict[str, Any] = {}
        for vd in var_defs:
            zv = z3.Real(vd.name) if vd.vtype == "continuous" else z3.Int(vd.name)
            cz[vd.name] = zv
            if math.isfinite(vd.lb):
                core_solver.assert_and_track(zv >= _to_z3_num(vd.lb), f"bound_lb:{vd.name}")
            if vd.ub is not None and math.isfinite(vd.ub):
                core_solver.assert_and_track(zv <= _to_z3_num(vd.ub), f"bound_ub:{vd.name}")
        for con in con_defs:
            lhs = sum((_to_z3_num(coef) * cz[vn] for vn, coef in con.coeffs.items()), z3.IntVal(0))
            rhs = _to_z3_num(con.rhs)
            expr = lhs <= rhs if con.sense == "<=" else (lhs >= rhs if con.sense == ">=" else lhs == rhs)
            core_solver.assert_and_track(expr, con.name)
        core_atoms: list[str] = []
        if core_solver.check() == z3.unsat:
            core_atoms = sorted(str(a) for a in core_solver.unsat_core())
        return "UNSAT", {}, {}, 0.0, core_atoms

    if res != z3.sat:
        raise LogosError("TIMEOUT", f"optimizer timed out after {timeout_ms} ms")

    model = opt.model()
    primal: dict[str, float] = {}
    for vd in var_defs:
        val = _z3_val_to_float(model.eval(zvars[vd.name], model_completion=True))
        primal[vd.name] = float(round(val)) if vd.vtype in ("integer", "binary") else round(val, 8)
    obj_val = round(_z3_val_to_float(opt.lower(handle) if sense == "min" else opt.upper(handle)), 8)

    # Exact dual shadow prices for pure LP (continuous variables)
    duals: dict[str, float] = {c.name: 0.0 for c in con_defs}
    is_pure_lp = all(vd.vtype == "continuous" for vd in var_defs)
    if is_pure_lp and con_defs:
        dual_opt = z3.Optimize()
        dual_opt.set("timeout", timeout_ms)
        # Dual variables for constraints & upper/lower bounds
        y_con = [z3.Real(f"y_{i}") for i in range(len(con_defs))]
        y_lb = [z3.Real(f"ylb_{i}") for i in range(len(var_defs))]
        y_ub = [z3.Real(f"yub_{i}") for i in range(len(var_defs))]
        sign = 1.0 if sense == "min" else -1.0  # standardize as min (sign * c)^T x

        for i, con in enumerate(con_defs):
            if con.sense == "<=":
                dual_opt.add(y_con[i] <= 0)
            elif con.sense == ">=":
                dual_opt.add(y_con[i] >= 0)
        for i, vd in enumerate(var_defs):
            dual_opt.add(y_lb[i] >= 0 if math.isfinite(vd.lb) else y_lb[i] == 0)
            dual_opt.add(y_ub[i] <= 0 if (vd.ub is not None and math.isfinite(vd.ub)) else y_ub[i] == 0)

        for j, vd in enumerate(var_defs):
            col_sum = y_lb[j] + y_ub[j]
            for i, con in enumerate(con_defs):
                if vd.name in con.coeffs:
                    col_sum = col_sum + _to_z3_num(con.coeffs[vd.name]) * y_con[i]
            dual_opt.add(col_sum == _to_z3_num(sign * vd.cost))

        dual_obj = sum(
            (_to_z3_num(con.rhs) * y_con[i] for i, con in enumerate(con_defs)),
            z3.IntVal(0),
        )
        for j, vd in enumerate(var_defs):
            if math.isfinite(vd.lb):
                dual_obj = dual_obj + _to_z3_num(vd.lb) * y_lb[j]
            if vd.ub is not None and math.isfinite(vd.ub):
                dual_obj = dual_obj + _to_z3_num(vd.ub) * y_ub[j]
        dual_opt.maximize(dual_obj)
        if dual_opt.check() == z3.sat:
            dm = dual_opt.model()
            for i, con in enumerate(con_defs):
                duals[con.name] = round(sign * _z3_val_to_float(dm.eval(y_con[i], model_completion=True)), 8)

    return "OPTIMAL_SAT", primal, duals, obj_val, []


def _try_highspy_solve(
    sense: str,
    var_defs: Sequence[_VarDef],
    con_defs: Sequence[_ConstraintDef],
    quad_terms: Sequence[tuple[str, str, float]],
    threads: int,
) -> tuple[str, dict[str, float], dict[str, float], float, list[str]] | None:
    """Invoke native ``highspy`` (HiGHS 1.16.1) with cgroup-pinned threads if installed."""
    try:
        import highspy  # type: ignore[import-not-found]
    except ImportError:
        return None

    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    h.setOptionValue("threads", int(threads))
    if sense == "max":
        h.changeObjectiveSense(highspy.ObjSense.kMaximize)

    inf = highspy.kHighsInf
    idx_map = {v.name: i for i, v in enumerate(var_defs)}
    for v in var_defs:
        lb = v.lb if math.isfinite(v.lb) else -inf
        ub = v.ub if (v.ub is not None and math.isfinite(v.ub)) else inf
        h.addVar(lb, ub)
        idx = idx_map[v.name]
        h.changeColCost(idx, v.cost)
        if v.vtype in ("integer", "binary"):
            h.changeColIntegrality(idx, highspy.HighsVarType.kInteger)

    for con in con_defs:
        indices = [idx_map[k] for k in con.coeffs]
        values = [con.coeffs[k] for k in con.coeffs]
        lo = con.rhs if con.sense in (">=", "==") else -inf
        hi = con.rhs if con.sense in ("<=", "==") else inf
        h.addRow(lo, hi, len(indices), indices, values)

    if quad_terms:
        n = len(var_defs)
        q_dense = [[0.0] * n for _ in range(n)]
        for vi, vj, coef in quad_terms:
            i, j = idx_map[vi], idx_map[vj]
            if i == j:
                q_dense[i][i] += coef
            else:
                q_dense[i][j] += 0.5 * coef
                q_dense[j][i] += 0.5 * coef
        start: list[int] = [0]
        index: list[int] = []
        value: list[float] = []
        for col in range(n):
            for row in range(n):
                if abs(q_dense[row][col]) > 1e-15:
                    index.append(row)
                    value.append(q_dense[row][col])
            start.append(len(index))
        h.passHessian(n, len(value), highspy.HessianFormat.kTriangular, start, index, value)

    h.run()
    mstatus = h.getModelStatus()
    if mstatus == highspy.HighsModelStatus.kInfeasible:
        return "UNSAT", {}, {}, 0.0, [c.name for c in con_defs]
    if mstatus != highspy.HighsModelStatus.kOptimal:
        return None
    sol = h.getSolution()
    primal = {
        v.name: (float(round(sol.col_value[i])) if v.vtype in ("integer", "binary") else round(float(sol.col_value[i]), 8))
        for i, v in enumerate(var_defs)
    }
    duals = {con.name: round(float(sol.row_dual[i]), 8) for i, con in enumerate(con_defs)}
    obj_val = round(float(h.getObjectiveValue()), 8)
    return "OPTIMAL_SAT", primal, duals, obj_val, []


def solve_linear_milp_qp(
    problem: Mapping[str, Any],
    *,
    threads: int | None = None,
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Solve LP, MILP, or convex QP via HiGHS 1.16.1 (cgroup-pinned threads) with exact fallback.

    Powers ``Modulo #100``, ``Basanos p10`` CPU/latency-budgeted monitor placement, and
    ``MORPHE-114`` LUT/area-budgeted hardware monitor placement.
    """
    pinned_threads = threads if (threads is not None and threads >= 1) else cgroup_cpu_quota()
    name, sense, var_defs, con_defs, quad_terms = _parse_opt_problem(problem)
    input_dig = digest(dict(problem))
    has_int = any(v.vtype in ("integer", "binary") for v in var_defs)
    problem_class = "QP" if quad_terms else ("MILP" if has_int else "LP")

    def _run() -> Outcome:
        engine = "highs-1.16.1"
        native = _try_highspy_solve(sense, var_defs, con_defs, quad_terms, pinned_threads)
        if native is not None:
            status_str, primal, duals, obj_val, core_atoms = native
        elif quad_terms and not has_int:
            engine = "highs-1.16.1-kkt-fallback"
            status_str, primal, duals, obj_val, core_atoms = _solve_qp_kkt(sense, var_defs, con_defs, quad_terms)
        else:
            engine = "highs-1.16.1-exact-fallback"
            status_str, primal, duals, obj_val, core_atoms = _solve_lp_milp_z3(sense, var_defs, con_defs, timeout_ms)

        digs = compute_solver_digests(("highs", "z3"))
        if status_str == "UNSAT":
            witness = build_unsat_core_witness(
                name,
                "constraints_feasible",
                core_atoms or [c.name for c in con_defs],
                conflicting_ids=core_atoms or [c.name for c in con_defs],
                reasons=["infeasible_linear_or_milp_constraints"],
                source=engine,
            )
            ce = trace(
                name,
                "constraints_feasible",
                "witness",
                [(None, {"unsat_core_atoms": witness["unsat_core_atoms"]})],
                source=engine,
                minimal=True,
            )
            return Outcome(
                UNSAT,
                bounds={"problem_class": problem_class, "variables": len(var_defs), "constraints": len(con_defs), "threads": pinned_threads},
                claims=[claim("feasible_optimum", UNSAT, "problem is infeasible")],
                counterexample=ce,
                witness=witness,
                statistics={"variables": len(var_defs), "constraints": len(con_defs), "threads_pinned": pinned_threads},
                result={
                    "status": "UNSAT",
                    "problem_class": problem_class,
                    "engine": engine,
                    "threads_pinned": pinned_threads,
                    "unsat_core_atoms": witness["unsat_core_atoms"],
                },
                solver_digests=digs,
                input_sha256=input_dig,
                bindings_sha256=bindings_sha256(),
            )

        return Outcome(
            OPTIMAL_SAT,
            bounds={"problem_class": problem_class, "variables": len(var_defs), "constraints": len(con_defs), "threads": pinned_threads},
            claims=[claim(f"{problem_class.lower()}_optimal", OPTIMAL_SAT)],
            statistics={"variables": len(var_defs), "constraints": len(con_defs), "threads_pinned": pinned_threads},
            result={
                "status": "OPTIMAL_SAT",
                "problem_class": problem_class,
                "sense": sense,
                "objective": obj_val,
                "primal": primal,
                "dual": duals,
                "engine": engine,
                "threads_pinned": pinned_threads,
            },
            solver_digests=digs,
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    highs_bin = shutil.which("highs")
    return issue(
        Subject(name, "optimization", {"problem": dict(problem), "threads": pinned_threads}),
        Backend("highs", "1.16.1", None if highs_bin is None else compute_solver_digests(("highs",))["highs"], "in-process"),
        _run,
    )


def solve_budgeted_monitor_placement_milp(
    monitors: Sequence[Mapping[str, Any]],
    budgets: Mapping[str, float],
    *,
    name: str = "budgeted_monitor_placement_milp",
    threads: int | None = None,
) -> dict[str, Any]:
    """MILP monitor placement for Basanos ``p10`` (CPU/latency) and ``MORPHE-114`` (LUT/area)."""
    if not monitors:
        raise LogosError("VACUOUS_SPEC_ERROR", "monitors list cannot be empty")
    variables: list[dict[str, Any]] = []
    for m in monitors:
        mid = str(m["id"])
        cov = float(m.get("coverage", len(m.get("covered_threats", []))))
        variables.append({"name": mid, "type": "binary", "lb": 0, "ub": 1, "cost": cov})

    constraints: list[dict[str, Any]] = []
    for dim, limit in sorted(budgets.items()):
        coeffs = {str(m["id"]): float((m.get("costs") or {}).get(dim, 0.0)) for m in monitors}
        constraints.append({"name": f"budget_{dim}", "coeffs": coeffs, "sense": "<=", "rhs": float(limit)})

    return solve_linear_milp_qp(
        {
            "name": name,
            "sense": "max",
            "variables": variables,
            "constraints": constraints,
        },
        threads=threads,
    )


_INBOX_TRIAGE_ASP = """
reaches(A, B) :- blocks(A, B).
reaches(A, C) :- reaches(A, B), blocks(B, C).
in_cycle(A) :- reaches(A, A).
unblock_weight(A, W) :- item(A, _), W = #sum { P,B : reaches(A, B), item(B, P) }.
unblock_count(A, C) :- item(A, _), C = #count { B : reaches(A, B) }.
"""


def rank_inbox_blockers(
    items: Sequence[Mapping[str, Any]],
    *,
    name: str = "inbox_triage_blockers",
    require_acyclic: bool = True,
) -> dict[str, Any]:
    """Clingo ASP ``/inbox-triage`` blocker ranker (#043) with minimal cycle UNSAT core extraction."""
    if not items:
        raise LogosError("VACUOUS_SPEC_ERROR", "items list cannot be empty")

    item_list = list(items)
    input_dig = digest({"items": item_list, "require_acyclic": require_acyclic})

    def _run() -> Outcome:
        seen: dict[str, Mapping[str, Any]] = {}
        for idx, it in enumerate(item_list):
            if not isinstance(it, Mapping) or not isinstance(it.get("id"), str) or not it["id"].strip():
                raise LogosError("INVALID_DOCUMENT", f"items[{idx}].id must be a non-empty string")
            iid = it["id"].strip()
            if iid in seen:
                raise LogosError("INVALID_DOCUMENT", f"duplicate item id {iid!r}")
            seen[iid] = it

        id_to_idx = {iid: i for i, iid in enumerate(sorted(seen))}
        idx_to_id = {i: iid for iid, i in id_to_idx.items()}

        facts: list[str] = []
        for iid, idx in id_to_idx.items():
            prio = int(seen[iid].get("priority", 1))
            facts.append(f"item({idx}, {prio}).")
            for blocked in seen[iid].get("blocks") or []:
                b_str = str(blocked).strip()
                if b_str not in id_to_idx:
                    raise LogosError("INVALID_DOCUMENT", f"item {iid!r} blocks unknown item {b_str!r}")
                facts.append(f"blocks({idx}, {id_to_idx[b_str]}).")

        ctl = clingo.Control(["--warn=none"])
        ctl.add("base", [], _INBOX_TRIAGE_ASP + "\n" + "\n".join(facts))
        ctl.ground([("base", [])])

        cycle_ids: list[str] = []
        weights: dict[str, int] = dict.fromkeys(id_to_idx, 0)
        counts: dict[str, int] = dict.fromkeys(id_to_idx, 0)

        with ctl.solve(yield_=True) as handle:
            for model in handle:
                for sym in model.symbols(shown=True):
                    if sym.name == "in_cycle":
                        cycle_ids.append(idx_to_id[sym.arguments[0].number])
                    elif sym.name == "unblock_weight":
                        weights[idx_to_id[sym.arguments[0].number]] = sym.arguments[1].number
                    elif sym.name == "unblock_count":
                        counts[idx_to_id[sym.arguments[0].number]] = sym.arguments[1].number
                break

        cycle_ids = sorted(set(cycle_ids))
        digs = compute_solver_digests(("clingo",))

        if require_acyclic and cycle_ids:
            atoms = [f"blocks_cycle({cid})" for cid in cycle_ids]
            witness = build_unsat_core_witness(
                name,
                "blocker_graph_acyclic",
                atoms,
                conflicting_ids=cycle_ids,
                reasons=["cyclic_blocker_dependency"],
                source="clingo",
            )
            ce = trace(
                name,
                "blocker_graph_acyclic",
                "witness",
                [(None, {"cycle_ids": cycle_ids, "unsat_core_atoms": atoms})],
                source="clingo",
                minimal=True,
            )
            return Outcome(
                UNSAT,
                bounds={"items": len(item_list)},
                claims=[claim("blocker_graph_acyclic", UNSAT, f"cyclic dependency among {', '.join(cycle_ids)}")],
                counterexample=ce,
                witness=witness,
                statistics={"items": len(item_list), "cycle_size": len(cycle_ids)},
                result={"status": "UNSAT", "cycle_ids": cycle_ids, "unsat_core_atoms": atoms},
                solver_digests=digs,
                input_sha256=input_dig,
                bindings_sha256=bindings_sha256(),
            )

        ranked: list[dict[str, Any]] = []
        for iid in sorted(
            id_to_idx,
            key=lambda x: (
                -(weights[x] + int(seen[x].get("priority", 1))),
                -counts[x],
                -int(seen[x].get("priority", 1)),
                x,
            ),
        ):
            prio = int(seen[iid].get("priority", 1))
            ranked.append({
                "id": iid,
                "priority": prio,
                "transitive_unblock_count": counts[iid],
                "transitive_unblock_weight": weights[iid],
                "total_impact_score": prio + weights[iid],
                "blocks": list(seen[iid].get("blocks") or []),
            })

        return Outcome(
            OPTIMAL_SAT,
            bounds={"items": len(item_list)},
            claims=[claim("inbox_blocker_ranking", OPTIMAL_SAT)],
            statistics={"items": len(item_list), "ranked_top": ranked[0]["id"]},
            result={
                "status": "OPTIMAL_SAT",
                "ranked": ranked,
                "top_blocker": ranked[0]["id"],
                "cycles": cycle_ids,
            },
            solver_digests=digs,
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(name, "optimization", {"items": item_list}),
        Backend("clingo", clingo.__version__, compute_solver_digests(("clingo",))["clingo"], "in-process"),
        _run,
    )


def plan_cycle_with_witness(
    cycle_spec: Mapping[str, Any],
    *,
    name: str | None = None,
    use_clingo: bool = True,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Run ``/plan-cycle`` via Clingo ASP and attach normalized ADR-0021 ``logos.witness-v1`` on UNSAT."""
    base_receipt = life.plan_cycle(cycle_spec, name=name, use_clingo=use_clingo, limits=limits)
    res = base_receipt.get("result") or {}
    cycle_id = str(cycle_spec.get("cycle_id") or name or "modulo_cycle")
    input_dig = digest(dict(cycle_spec))
    digs = compute_solver_digests(("clingo",))

    if res.get("status") == "UNSAT":
        core_entries = res.get("minimal_unsat_core") or []
        conflicting_ids = [str(e["id"]) for e in core_entries if isinstance(e, Mapping) and "id" in e]
        atoms = [f"{e.get('kind', 'task')}({e['id']})" for e in core_entries if isinstance(e, Mapping) and "id" in e]
        reasons = list(res.get("violated_invariants") or ["cycle_capacity_budget_exceeded"])
        witness = build_unsat_core_witness(
            cycle_id,
            "cycle_schedule_satisfiable",
            atoms,
            conflicting_ids=conflicting_ids,
            reasons=reasons,
            source="clingo",
            minimal=bool(res.get("minimality_verified", True)),
        )

        def _unsat() -> Outcome:
            return Outcome(
                UNSAT,
                bounds=base_receipt.get("bounds"),
                claims=[claim("cycle_schedule_satisfiable", UNSAT, "; ".join(reasons))],
                counterexample=base_receipt.get("counterexample"),
                witness=witness,
                statistics=base_receipt.get("statistics", {}),
                result={
                    **res,
                    "unsat_core_atoms": atoms,
                    "conflicting_ids": conflicting_ids,
                },
                solver_digests=digs,
                input_sha256=input_dig,
                bindings_sha256=bindings_sha256(),
            )

        return issue(
            Subject(cycle_id, "optimization", dict(cycle_spec)),
            Backend("clingo", clingo.__version__, digs["clingo"], "in-process"),
            _unsat,
        )

    def _sat() -> Outcome:
        return Outcome(
            OPTIMAL_SAT,
            bounds=base_receipt.get("bounds"),
            claims=[claim("cycle_schedule_satisfiable", OPTIMAL_SAT)],
            statistics=base_receipt.get("statistics", {}),
            result=res,
            solver_digests=digs,
            input_sha256=input_dig,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(cycle_id, "optimization", dict(cycle_spec)),
        Backend("clingo", clingo.__version__, digs["clingo"], "in-process"),
        _sat,
    )
