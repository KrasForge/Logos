"""Logos <-> Chora Co-Verification Seam: Z3 fixed-point feasibility envelope solver (MEV-108).

Encodes exact EVM fixed-point constraints (``uint256``, WAD ``1e18``, RAY ``1e27``, Q64.96 ``2^96``)
with explicit integer overflow guards, flash-loan callback solvency invariants, and strictly
positive net profit (``out > principal + flash_fee + gas``). Emits a canonical ``logos.envelope-v1``
payload inside a ``logos.receipt-v1`` receipt ready to seed ``chora-mev.template.json``.
"""

from __future__ import annotations

import time
from collections.abc import Mapping
from typing import Any

import z3

from ..contracts import LogosError, digest
from ..counterexample import trace
from ..receipt import BOUNDED, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst

ENVELOPE_SCHEMA = "logos.envelope-v1"
UINT256_MAX = (1 << 256) - 1
U512_MAX = (1 << 512) - 1
WAD = 10**18
RAY = 10**27
Q64_96 = 1 << 96
Q128_192 = 1 << 192
BPS = 10_000

PRECISION_SCALES: dict[str, int] = {
    "uint256": 1,
    "wad": WAD,
    "ray": RAY,
    "q64_96": Q64_96,
}

_ARCHETYPE_DEFAULT_MODEL: dict[str, str] = {
    "LT-01": "constant_product_arb",
    "LT-02": "state_crank",
    "LT-03": "dutch_liquidation",
    "LT-04": "oracle_lag",
    "LT-05": "exotic_wrapper",
    "LT-06": "constant_product_arb",
}


def _parse_int_param(
    spec: Mapping[str, Any],
    key: str,
    *,
    required: bool = True,
    default: int | None = None,
    min_val: int = 0,
    max_val: int = UINT256_MAX,
    market_param: bool = True,
) -> int:
    if key not in spec or spec[key] is None:
        if not required and default is not None:
            return default
        code = "NEEDS_MARKET" if market_param else "INVALID_DOCUMENT"
        raise LogosError(code, f"missing required parameter {key!r}")
    raw = spec[key]
    if isinstance(raw, bool):
        raise LogosError("INVALID_DOCUMENT", f"parameter {key!r} must be an integer or decimal string, not bool")
    if isinstance(raw, int):
        val = raw
    elif isinstance(raw, str):
        text = raw.strip()
        try:
            val = int(text, 16) if text.startswith("0x") else int(text)
        except ValueError as exc:
            raise LogosError("INVALID_DOCUMENT", f"parameter {key!r} is not a valid integer: {raw!r}") from exc
    else:
        raise LogosError("INVALID_DOCUMENT", f"parameter {key!r} must be an integer or decimal string")
    if val < min_val or val > max_val:
        raise LogosError("INVALID_DOCUMENT", f"parameter {key!r}={val} out of range [{min_val}, {max_val}]")
    return val


def _floor_div_constraint(q: Any, num: Any, den: Any) -> list[Any]:
    """Exact EVM unsigned integer floor division: ``q == floor(num / den)`` with ``den > 0``."""
    return [den > 0, q >= 0, q * den <= num, (q + 1) * den > num]


def _ceil_div_constraint(q: Any, num: Any, den: Any) -> list[Any]:
    """Conservative ceiling division for fees: ``q == ceil(num / den)`` with ``den > 0``."""
    return [den > 0, q >= 0, q * den >= num, (q - 1) * den < num]


def _price_ratio(spec: Mapping[str, Any], prefix: str, precision: str) -> tuple[int, int]:
    """Extract a positive fixed-point price ratio ``(num, den)`` in WAD, RAY, or Q64.96."""
    if f"{prefix}_sqrt_price_x96" in spec and spec[f"{prefix}_sqrt_price_x96"] is not None:
        sq = _parse_int_param(spec, f"{prefix}_sqrt_price_x96", min_val=1, max_val=(1 << 160) - 1)
        return (sq * sq, Q128_192)
    if f"{prefix}_ray" in spec and spec[f"{prefix}_ray"] is not None:
        return (_parse_int_param(spec, f"{prefix}_ray", min_val=1), RAY)
    if f"{prefix}_wad" in spec and spec[f"{prefix}_wad"] is not None:
        return (_parse_int_param(spec, f"{prefix}_wad", min_val=1), WAD)
    if precision == "q64_96" and prefix in spec:
        sq = _parse_int_param(spec, prefix, min_val=1, max_val=(1 << 160) - 1)
        return (sq * sq, Q128_192)
    scale = PRECISION_SCALES.get(precision, WAD)
    return (_parse_int_param(spec, f"{prefix}_wad", min_val=1), scale)


def _eval_int(model: z3.ModelRef, expr: Any) -> int:
    val = model.eval(expr, model_completion=True)
    return int(val.as_long()) if z3.is_int_value(val) else 0


def _build_envelope_problem(
    spec: Mapping[str, Any],
) -> tuple[
    z3.Solver,
    dict[str, Any],
    int,
    int,
    dict[str, Any],
]:
    """Build the Z3 fixed-point constraint system for an archetype spec.

    Returns ``(solver, sym_vars, domain_min, domain_max, meta)``.
    """
    archetype = str(spec.get("archetype") or "LT-01")
    model_kind = str(spec.get("model") or _ARCHETYPE_DEFAULT_MODEL.get(archetype, "constant_product_arb"))
    precision = str(spec.get("precision") or "wad").lower()
    if precision not in PRECISION_SCALES:
        raise LogosError("INVALID_DOCUMENT", f"unsupported precision {precision!r}; expected one of {sorted(PRECISION_SCALES)}")

    wide_intermediate = bool(spec.get("wide_intermediate", True))
    inter_max = U512_MAX if wide_intermediate else UINT256_MAX

    gas_cost_wei = _parse_int_param(spec, "gas_cost_wei", required=True)
    flash_fee_bps = _parse_int_param(spec, "flash_fee_bps", required=False, default=0, max_val=BPS)
    min_profit_wei = _parse_int_param(spec, "min_profit_wei", required=False, default=1, min_val=1)
    min_input_wad = _parse_int_param(spec, "min_input_wad", required=False, default=1, min_val=1)
    max_input_wad = _parse_int_param(spec, "max_input_wad", required=True, min_val=1)
    if min_input_wad > max_input_wad:
        raise LogosError("INVALID_DOCUMENT", "min_input_wad must be <= max_input_wad")

    solver = z3.Solver()
    x_in = z3.Int("x_in")
    principal = z3.Int("principal")
    flash_fee = z3.Int("flash_fee")
    repay = z3.Int("repay")
    out_wei = z3.Int("out_wei")
    gross_profit = z3.Int("gross_profit")
    net_profit = z3.Int("net_profit")

    solver.add(x_in >= min_input_wad, x_in <= max_input_wad)
    solver.add(out_wei >= 0, out_wei <= UINT256_MAX)
    solver.add(principal >= 0, principal <= UINT256_MAX)
    solver.add(repay >= 0, repay <= UINT256_MAX)

    sym: dict[str, Any] = {
        "x_in": x_in,
        "principal": principal,
        "flash_fee": flash_fee,
        "repay": repay,
        "out_wei": out_wei,
        "gross_profit": gross_profit,
        "net_profit": net_profit,
    }
    meta: dict[str, Any] = {
        "archetype": archetype,
        "model": model_kind,
        "precision": precision,
        "gas_cost_wei": gas_cost_wei,
        "flash_fee_bps": flash_fee_bps,
        "min_profit_wei": min_profit_wei,
        "wide_intermediate": wide_intermediate,
    }

    if model_kind == "constant_product_arb":
        raw_pools = spec.get("pools")
        if not isinstance(raw_pools, list) or len(raw_pools) < 2:
            raise LogosError("NEEDS_MARKET", "constant_product_arb requires at least 2 explicit pools")
        solver.add(principal == x_in)
        curr = x_in
        for idx, pool in enumerate(raw_pools):
            if not isinstance(pool, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"pools[{idx}] must be an object")
            r_in = _parse_int_param(pool, "reserve_in", min_val=1)
            r_out = _parse_int_param(pool, "reserve_out", min_val=1)
            fee_bps = _parse_int_param(pool, "fee_bps", required=False, default=30, max_val=BPS - 1)
            gamma = BPS - fee_bps
            hop_out = out_wei if idx == len(raw_pools) - 1 else z3.Int(f"hop_out_{idx}")
            num = curr * gamma * r_out
            den = r_in * BPS + curr * gamma
            # Overflow guards on intermediate numerator/denominator
            solver.add(num <= inter_max, den <= inter_max)
            solver.add(hop_out >= 0, hop_out <= UINT256_MAX, hop_out < r_out)
            solver.add(*_floor_div_constraint(hop_out, num, den))
            curr = hop_out

        # Optional LT-01 fork-drift reference curve comparison: out_target > out_ref + gas
        ref_pools = spec.get("ref_pools")
        if isinstance(ref_pools, list) and len(ref_pools) >= 2:
            ref_curr = x_in
            ref_out = z3.Int("ref_out_wei")
            sym["ref_out_wei"] = ref_out
            for idx, rpool in enumerate(ref_pools):
                if not isinstance(rpool, Mapping):
                    raise LogosError("INVALID_DOCUMENT", f"ref_pools[{idx}] must be an object")
                rr_in = _parse_int_param(rpool, "reserve_in", min_val=1)
                rr_out = _parse_int_param(rpool, "reserve_out", min_val=1)
                rfee = _parse_int_param(rpool, "fee_bps", required=False, default=30, max_val=BPS - 1)
                rgamma = BPS - rfee
                rhop = ref_out if idx == len(ref_pools) - 1 else z3.Int(f"ref_hop_out_{idx}")
                rnum = ref_curr * rgamma * rr_out
                rden = rr_in * BPS + ref_curr * rgamma
                solver.add(rnum <= inter_max, rden <= inter_max)
                solver.add(rhop >= 0, rhop <= UINT256_MAX, rhop < rr_out)
                solver.add(*_floor_div_constraint(rhop, rnum, rden))
                ref_curr = rhop
            solver.add(out_wei > ref_out + gas_cost_wei)

    elif model_kind == "state_crank":
        # LT-02: x_in represents accrued untracked balance delta (or elapsed seconds * rate)
        bounty_bps = _parse_int_param(spec, "bounty_bps", required=True, min_val=1, max_val=BPS)
        uses_principal = bool(spec.get("uses_flash_principal", False))
        solver.add(principal == (x_in if uses_principal else 0))
        num = x_in * bounty_bps
        solver.add(num <= inter_max)
        if uses_principal:
            bounty = z3.Int("bounty_wei")
            sym["bounty_wei"] = bounty
            solver.add(*_floor_div_constraint(bounty, num, BPS))
            solver.add(out_wei == principal + bounty)
        else:
            solver.add(*_floor_div_constraint(out_wei, num, BPS))

    elif model_kind == "dutch_liquidation":
        # LT-03: debt_repaid = x_in, time_elapsed = t_sec in [0, t_max_sec]
        # collateral_out = floor(x_in * discount(t) / scale), value_out = floor(collateral_out * dex_price / p_den)
        scale = RAY if precision == "ray" else WAD
        base_key = "base_discount_ray" if precision == "ray" else "base_discount_wad"
        slope_key = "decay_slope_per_sec_ray" if precision == "ray" else "decay_slope_per_sec_wad"
        cap_key = "max_discount_ray" if precision == "ray" else "max_discount_wad"
        base_disc = _parse_int_param(spec, base_key, required=True, min_val=1)
        slope_disc = _parse_int_param(spec, slope_key, required=True, min_val=0)
        max_disc = _parse_int_param(spec, cap_key, required=True, min_val=base_disc)
        t_max_sec = _parse_int_param(spec, "t_max_sec", required=True, min_val=0, max_val=86400 * 30)
        p_num, p_den = _price_ratio(spec, "dex_price", precision)
        slippage_bps = _parse_int_param(spec, "slippage_bps", required=False, default=0, max_val=BPS - 1)

        t_sec = z3.Int("t_sec")
        disc = z3.Int("discount_scaled")
        collat_out = z3.Int("collateral_out")
        sym["t_sec"] = t_sec
        sym["discount_scaled"] = disc
        sym["collateral_out"] = collat_out
        meta["t_max_sec"] = t_max_sec

        solver.add(principal == x_in)
        solver.add(t_sec >= 0, t_sec <= t_max_sec)
        raw_disc = base_disc + slope_disc * t_sec
        solver.add(raw_disc <= inter_max)
        solver.add(disc == z3.If(raw_disc <= max_disc, raw_disc, max_disc))
        c_num = x_in * disc
        solver.add(c_num <= inter_max)
        solver.add(collat_out >= 0, collat_out <= UINT256_MAX)
        solver.add(*_floor_div_constraint(collat_out, c_num, scale))

        eff_num = collat_out * p_num * (BPS - slippage_bps)
        eff_den = p_den * BPS
        solver.add(eff_num <= inter_max, eff_den <= inter_max)
        solver.add(*_floor_div_constraint(out_wei, eff_num, eff_den))

    elif model_kind == "oracle_lag":
        # LT-04: stale oracle price vs market price (WAD, RAY, or Q64.96) with quadratic/linear slippage
        op_num, op_den = _price_ratio(spec, "oracle_price", precision)
        mp_num, mp_den = _price_ratio(spec, "market_price", precision)
        protocol_fee_bps = _parse_int_param(spec, "protocol_fee_bps", required=False, default=0, max_val=BPS - 1)
        slippage_bps = _parse_int_param(spec, "dex_slippage_bps", required=False, default=0, max_val=BPS - 1)
        impact_wad = _parse_int_param(spec, "price_impact_per_wad", required=False, default=0)

        solver.add(principal == x_in)
        # Gross minted/acquired units at stale oracle, sold at market price:
        # base_out = floor(x_in * (mp_num * op_den) * (BPS - protocol_fee) * (BPS - slippage) / (mp_den * op_num * BPS^2))
        base_out = z3.Int("base_out_wei")
        sym["base_out_wei"] = base_out
        num = x_in * mp_num * op_den * (BPS - protocol_fee_bps) * (BPS - slippage_bps)
        den = mp_den * op_num * BPS * BPS
        solver.add(num <= inter_max, den <= inter_max)
        solver.add(base_out >= 0, base_out <= UINT256_MAX)
        solver.add(*_floor_div_constraint(base_out, num, den))

        if impact_wad > 0:
            impact_loss = z3.Int("impact_loss_wei")
            sym["impact_loss_wei"] = impact_loss
            imp_num = impact_wad * x_in * x_in
            imp_den = WAD * WAD
            solver.add(imp_num <= inter_max)
            solver.add(*_floor_div_constraint(impact_loss, imp_num, imp_den))
            solver.add(base_out >= impact_loss)
            solver.add(out_wei == base_out - impact_loss)
        else:
            solver.add(out_wei == base_out)

    elif model_kind == "exotic_wrapper":
        # LT-05: |actual_balance - cached_reserve| > theta, fee-on-transfer + exit haircut
        actual_bal = _parse_int_param(spec, "actual_balance_wad", required=True, min_val=0)
        cached_res = _parse_int_param(spec, "cached_reserve_wad", required=True, min_val=0)
        theta = _parse_int_param(spec, "threshold_theta_wad", required=True, min_val=0)
        tax_bps = _parse_int_param(spec, "transfer_tax_bps", required=False, default=0, max_val=BPS - 1)
        haircut_bps = _parse_int_param(spec, "exit_haircut_bps", required=False, default=0, max_val=BPS - 1)
        capture_bps = _parse_int_param(spec, "divergence_capture_bps", required=False, default=BPS, max_val=BPS)

        divergence = abs(actual_bal - cached_res)
        meta["divergence_wad"] = divergence
        solver.add(principal == x_in)
        # Invariant divergence must strictly exceed theta
        solver.add(z3.IntVal(divergence) > z3.IntVal(theta))
        # Capturable surplus scales with min(x_in, divergence) net of tax and exit haircut
        effective_div = z3.If(x_in <= divergence, x_in, z3.IntVal(divergence))
        surplus = z3.Int("surplus_wei")
        sym["surplus_wei"] = surplus
        s_num = effective_div * capture_bps
        solver.add(s_num <= inter_max)
        solver.add(*_floor_div_constraint(surplus, s_num, BPS))
        pre_tax = x_in + surplus
        solver.add(pre_tax <= UINT256_MAX)
        o_num = pre_tax * (BPS - tax_bps) * (BPS - haircut_bps)
        o_den = BPS * BPS
        solver.add(o_num <= inter_max)
        solver.add(*_floor_div_constraint(out_wei, o_num, o_den))

    elif model_kind == "linear_quadratic":
        # Concave quadratic in WAD: out = x + floor(a*x/WAD) - floor(b*x^2/WAD^2)
        a_wad = _parse_int_param(spec, "linear_coeff_wad", required=True, min_val=1)
        b_wad = _parse_int_param(spec, "quadratic_coeff_wad", required=True, min_val=1)
        solver.add(principal == x_in)
        lin_gain = z3.Int("lin_gain_wei")
        quad_drag = z3.Int("quad_drag_wei")
        sym["lin_gain_wei"] = lin_gain
        sym["quad_drag_wei"] = quad_drag
        l_num = a_wad * x_in
        q_num = b_wad * x_in * x_in
        solver.add(l_num <= inter_max, q_num <= inter_max)
        solver.add(*_floor_div_constraint(lin_gain, l_num, WAD))
        solver.add(*_floor_div_constraint(quad_drag, q_num, WAD * WAD))
        solver.add(x_in + lin_gain >= quad_drag)
        solver.add(out_wei == x_in + lin_gain - quad_drag)

    else:
        raise LogosError("INVALID_DOCUMENT", f"unsupported envelope model kind {model_kind!r}")

    # Flash-loan callback solvency & strictly positive net profit invariants
    if flash_fee_bps == 0:
        solver.add(flash_fee == 0)
    else:
        ff_num = principal * flash_fee_bps
        solver.add(ff_num <= inter_max)
        solver.add(*_ceil_div_constraint(flash_fee, ff_num, BPS))

    solver.add(repay == principal + flash_fee)
    solver.add(out_wei >= repay)  # Flash-loan callback solvency invariant
    solver.add(gross_profit == out_wei - repay)
    solver.add(net_profit == gross_profit - gas_cost_wei)
    solver.add(out_wei > repay + gas_cost_wei)  # Strictly positive profit
    solver.add(net_profit >= min_profit_wei)

    return solver, sym, min_input_wad, max_input_wad, meta


def _check_with_budget(solver: z3.Solver, deadline: float) -> z3.CheckSatResult:
    rem_ms = int((deadline - time.monotonic()) * 1000)
    if rem_ms <= 20:
        return z3.unknown
    solver.set("timeout", rem_ms)
    return solver.check()


def _bisect_bound(
    solver: z3.Solver,
    var: Any,
    lo: int,
    hi: int,
    *,
    find_min: bool,
    deadline: float,
    max_iters: int = 32,
) -> tuple[int, z3.ModelRef | None]:
    """Tighten lower or upper feasibility bound using Z3 incremental push/pop binary search."""
    best = hi if find_min else lo
    best_model: z3.ModelRef | None = None
    low, high = lo, hi
    for _ in range(max_iters):
        if low >= high or time.monotonic() >= deadline:
            break
        mid = (low + high) // 2 if find_min else (low + high + 1) // 2
        solver.push()
        solver.add(var <= mid if find_min else var >= mid)
        verdict = _check_with_budget(solver, deadline)
        if verdict == z3.sat:
            m = solver.model()
            val = _eval_int(m, var)
            best = val
            best_model = m
            if find_min:
                high = val - 1
            else:
                low = val + 1
        elif verdict == z3.unsat:
            if find_min:
                low = mid + 1
            else:
                high = mid - 1
        else:
            solver.pop()
            break
        solver.pop()
    return best, best_model


def _eval_profit_at_x(
    solver: z3.Solver,
    sym: Mapping[str, Any],
    x_val: int,
    deadline: float,
) -> tuple[int, dict[str, int]] | None:
    """Evaluate exact Z3 witness and net profit at fixed ``x_in == x_val``."""
    solver.push()
    solver.add(sym["x_in"] == x_val)
    verdict = _check_with_budget(solver, deadline)
    if verdict != z3.sat:
        solver.pop()
        return None
    m = solver.model()
    profit = _eval_int(m, sym["net_profit"])
    snapshot = {k: _eval_int(m, v) for k, v in sym.items()}
    solver.pop()
    return profit, snapshot


def _find_optimal_witness(
    solver: z3.Solver,
    sym: Mapping[str, Any],
    min_wad: int,
    max_wad: int,
    seed_snapshot: dict[str, int],
    deadline: float,
    max_iters: int = 28,
) -> dict[str, int]:
    """Golden-section / ternary search over ``[min_wad, max_wad]``, every probe Z3-verified."""
    best_profit = seed_snapshot["net_profit"]
    best_snap = seed_snapshot

    # For Dutch liquidation, pin t_sec to t_max_sec when maximizing net profit at a given x
    lo, hi = min_wad, max_wad
    for _ in range(max_iters):
        if hi - lo <= 2 or time.monotonic() >= deadline:
            break
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        r1 = _eval_profit_at_x(solver, sym, m1, deadline)
        r2 = _eval_profit_at_x(solver, sym, m2, deadline)
        if r1 is not None and r1[0] > best_profit:
            best_profit, best_snap = r1
        if r2 is not None and r2[0] > best_profit:
            best_profit, best_snap = r2
        if r1 is None and r2 is None:
            break
        p1 = r1[0] if r1 is not None else -1
        p2 = r2[0] if r2 is not None else -1
        if p1 < p2:
            lo = m1
        else:
            hi = m2

    # Also check endpoints (e.g., linear payoffs peak at max_wad)
    for endpoint in (min_wad, max_wad):
        res = _eval_profit_at_x(solver, sym, endpoint, deadline)
        if res is not None and res[0] > best_profit:
            best_profit, best_snap = res

    return best_snap


def solve_logos_envelope(
    archetype_spec: Mapping[str, Any],
    *,
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Solve the Z3 fixed-point feasibility envelope and emit canonical ``logos.envelope-v1``.

    Enforces ``uint256``/``U512`` overflow guards, flash-loan callback solvency
    (``out >= principal + flash_fee``), and strictly positive net profit
    (``out > principal + flash_fee + gas``). Returns a ``logos.receipt-v1`` whose ``result``
    is the canonical ``logos.envelope-v1`` JSON object ready to seed ``chora-mev.template.json``.
    """
    if not isinstance(archetype_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "archetype_spec must be a JSON object")
    if isinstance(timeout_ms, bool) or not isinstance(timeout_ms, int) or timeout_ms < 50 or timeout_ms > 60_000:
        raise LogosError("INVALID_DOCUMENT", "timeout_ms must be an integer in 50..60000")

    name = str(archetype_spec.get("name") or archetype_spec.get("target_id") or f"envelope_{archetype_spec.get('archetype', 'LT-01')}")

    def _run() -> Outcome:
        deadline = time.monotonic() + (timeout_ms / 1000.0)
        solver, sym, dom_min, dom_max, meta = _build_envelope_problem(archetype_spec)

        initial = _check_with_budget(solver, deadline)
        if initial == z3.unknown:
            return Outcome(
                UNKNOWN,
                bounds={"timeout_ms": timeout_ms, "precision": meta["precision"]},
                claims=[claim("envelope_feasible", UNKNOWN, "z3 timed out solving fixed-point constraints")],
                error=("TIMEOUT", f"z3 timed out after {timeout_ms}ms solving logos.envelope-v1"),
                result={
                    "schema": ENVELOPE_SCHEMA,
                    "archetype": meta["archetype"],
                    "model": meta["model"],
                    "precision": meta["precision"],
                    "z3_status": "unknown",
                    "envelope_bounds_wad": None,
                    "optimal_witness": None,
                },
            )

        if initial == z3.unsat:
            ce = trace(
                name,
                "envelope_feasible",
                "invariant",
                [(None, {
                    "archetype": meta["archetype"],
                    "model": meta["model"],
                    "precision": meta["precision"],
                    "domain": [str(dom_min), str(dom_max)],
                    "gas_cost_wei": str(meta["gas_cost_wei"]),
                    "flash_fee_bps": meta["flash_fee_bps"],
                    "reason": "no fixed-point input satisfies overflow guards, flash-loan solvency, and out > principal + fees + gas",
                })],
                source="z3",
                minimal=True,
            )
            envelope_body: dict[str, Any] = {
                "schema": ENVELOPE_SCHEMA,
                "archetype": meta["archetype"],
                "model": meta["model"],
                "precision": meta["precision"],
                "z3_status": "unsat",
                "envelope_bounds_wad": None,
                "optimal_witness": None,
                "invariants_checked": {
                    "uint256_overflow_free": True,
                    "flash_loan_callback_solvent": True,
                    "strictly_positive_profit": False,
                },
                "chora_template_seed": None,
            }
            envelope_body["envelope_digest"] = digest(envelope_body)
            return Outcome(
                REFUTED,
                bounds={"timeout_ms": timeout_ms, "precision": meta["precision"], "domain_max_wad": str(dom_max)},
                claims=[claim("envelope_feasible", REFUTED, "infeasible: no profitable fixed-point input exists")],
                counterexample=ce,
                statistics={"z3_status": "unsat"},
                result=envelope_body,
            )

        seed_model = solver.model()
        seed_snap = {k: _eval_int(seed_model, v) for k, v in sym.items()}
        x_seed = seed_snap["x_in"]

        # Tighten [min_wad, max_wad] using Z3 push/pop binary search
        min_wad, _ = _bisect_bound(solver, sym["x_in"], dom_min, x_seed, find_min=True, deadline=deadline)
        max_wad, _ = _bisect_bound(solver, sym["x_in"], x_seed, dom_max, find_min=False, deadline=deadline)
        if min_wad > max_wad:
            min_wad = max_wad = x_seed

        # For LT-03 Dutch liquidation, also solve minimal crossing timestamp t_cross
        t_cross_sec: int | None = None
        if "t_sec" in sym:
            t_seed = seed_snap["t_sec"]
            t_cross_sec, _ = _bisect_bound(solver, sym["t_sec"], 0, t_seed, find_min=True, deadline=deadline, max_iters=24)

        optimal_snap = _find_optimal_witness(solver, sym, min_wad, max_wad, seed_snap, deadline)

        optimal_witness: dict[str, Any] = {
            "input_wad": str(optimal_snap["x_in"]),
            "principal_wei": str(optimal_snap["principal"]),
            "flash_fee_wei": str(optimal_snap["flash_fee"]),
            "repay_wei": str(optimal_snap["repay"]),
            "out_wei": str(optimal_snap["out_wei"]),
            "gas_cost_wei": str(meta["gas_cost_wei"]),
            "gross_profit_wei": str(optimal_snap["gross_profit"]),
            "net_profit_wei": str(optimal_snap["net_profit"]),
        }
        if t_cross_sec is not None:
            optimal_witness["t_cross_sec"] = t_cross_sec
            optimal_witness["optimal_t_sec"] = optimal_snap["t_sec"]
        if "collateral_out" in optimal_snap:
            optimal_witness["collateral_out_wei"] = str(optimal_snap["collateral_out"])
        if "ref_out_wei" in optimal_snap:
            optimal_witness["ref_out_wei"] = str(optimal_snap["ref_out_wei"])

        chora_seed: dict[str, Any] = {
            "template": "chora-mev.template.json",
            "archetype": meta["archetype"],
            "model": meta["model"],
            "precision": meta["precision"],
            "envelope_bounds_wad": [str(min_wad), str(max_wad)],
            "seed_input_wad": str(optimal_snap["x_in"]),
            "flash_fee_bps": meta["flash_fee_bps"],
            "gas_cost_wei": str(meta["gas_cost_wei"]),
            "numeraire": str(archetype_spec.get("numeraire") or "WETH"),
        }
        if t_cross_sec is not None:
            chora_seed["t_cross_sec"] = t_cross_sec

        envelope_body = {
            "schema": ENVELOPE_SCHEMA,
            "archetype": meta["archetype"],
            "model": meta["model"],
            "precision": meta["precision"],
            "z3_status": "sat",
            "envelope_bounds_wad": [str(min_wad), str(max_wad)],
            "optimal_witness": optimal_witness,
            "invariants_checked": {
                "uint256_overflow_free": True,
                "flash_loan_callback_solvent": True,
                "strictly_positive_profit": True,
            },
            "chora_template_seed": chora_seed,
        }
        envelope_body["envelope_digest"] = digest(envelope_body)

        claims_list = [
            claim("uint256_overflow_free", BOUNDED),
            claim("flash_loan_callback_solvent", BOUNDED),
            claim("strictly_positive_profit", BOUNDED),
        ]
        return Outcome(
            worst(claims_list),
            bounds={
                "timeout_ms": timeout_ms,
                "precision": meta["precision"],
                "envelope_bounds_wad": [str(min_wad), str(max_wad)],
            },
            claims=claims_list,
            statistics={
                "z3_status": "sat",
                "envelope_width_wad": str(max_wad - min_wad),
                "optimal_net_profit_wei": str(optimal_snap["net_profit"]),
            },
            result=envelope_body,
        )

    receipt = issue(
        Subject(name, "smt", dict(archetype_spec)),
        Backend("z3", z3.get_version_string(), None, "in-process"),
        _run,
    )
    return receipt
