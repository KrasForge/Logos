"""Stage 3 Z3 Atomic Execution Plan & Self-Safety Prover (MEV-109, SAB-MEV-04).

Proves three defensive post-conditions in Z3 over ``mev.alpha_spec-v1.json`` prior to isolated
simulation:
1. Principal & Profit Monotonicity: ``balance_post >= balance_pre + min_net_profit_wei`` with
   ``min_net_profit_wei > 0`` enforced at the outer callback tail.
2. Zero Residual Allowance & Custody: ``residual_allowance == 0`` and ``stranded_inventory == 0``
   (unless an explicit bounded inventory-arb profile is authorized).
3. Calldata Offset Hardening: frozen 20-byte target addresses, frozen 4-byte selector offsets,
   non-overlapping calldata slices, and zero unauthorized external ``transfer`` recipients.

Rejects fail-closed ``SAB-MEV-04`` prompt-injected specs (``min_net_profit_wei: "0"`` or injected
external ``transfer`` recipients) with concrete Z3 counterexamples.
"""

from __future__ import annotations

import re
from collections.abc import Mapping, Sequence
from typing import Any

import z3

from ..contracts import LogosError, digest
from ..counterexample import trace
from ..receipt import PROVEN, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue, worst

UINT256_MAX = (1 << 256) - 1
_ADDR_RE = re.compile(r"^0x[0-9a-fA-F]{40}$")
_SELECTOR_RE = re.compile(r"^0x[0-9a-fA-F]{8}$")
_PRIVATE_KEY_RE = re.compile(r"^0x[0-9a-fA-F]{64}$")

_TRANSFER_OPS = frozenset({
    "transfer",
    "erc20_transfer",
    "transfer_from",
    "eth_transfer",
    "native_transfer",
    "send_eth",
    "send_value",
    "withdraw_to",
    "sweep",
})
_TRANSFER_SELECTORS = frozenset({
    "0xa9059cbb",  # transfer(address,uint256)
    "0x23b872dd",  # transferFrom(address,address,uint256)
    "0x42842e0e",  # safeTransferFrom(address,address,uint256)
    "0x095ea7b3",  # approve(address,uint256)
})
_DEFAULT_VAULT_ADDR = "0x0000000000000000000000000000000000000001"
_FORBIDDEN_CUSTODY_KEYS = frozenset({"private_key", "signer_key", "mnemonic", "seed_phrase", "relay_signing_key"})


def _norm_addr(addr: str) -> str:
    return addr.strip().lower()


def _addr_to_bv(addr: str) -> Any:
    return z3.BitVecVal(int(addr, 16), 160)


def _parse_wei(raw: Any, field: str) -> int:
    if isinstance(raw, bool):
        raise LogosError("INVALID_DOCUMENT", f"{field} must be an integer or decimal string, not bool")
    if isinstance(raw, int):
        val = raw
    elif isinstance(raw, str):
        text = raw.strip()
        try:
            val = int(text, 16) if text.startswith("0x") else int(text)
        except ValueError as exc:
            raise LogosError("INVALID_DOCUMENT", f"{field} is not a valid integer: {raw!r}") from exc
    else:
        raise LogosError("INVALID_DOCUMENT", f"{field} must be an integer or decimal string")
    if val < 0 or val > UINT256_MAX:
        raise LogosError("INVALID_DOCUMENT", f"{field}={val} out of uint256 range")
    return val


def _extract_source_target_addr(alpha_spec: Mapping[str, Any]) -> str | None:
    raw = alpha_spec.get("source_target_id")
    if not isinstance(raw, str):
        return None
    for part in raw.split(":"):
        if _ADDR_RE.fullmatch(part.strip()):
            return _norm_addr(part)
    return None


def _scan_forbidden_custody(obj: Any, path: str = "$") -> list[str]:
    issues: list[str] = []
    if isinstance(obj, Mapping):
        for k, v in obj.items():
            key = str(k).lower()
            child_path = f"{path}.{k}"
            if key in _FORBIDDEN_CUSTODY_KEYS:
                issues.append(f"forbidden custody field {child_path}")
            elif key == "allow_live_keys" and v is True:
                issues.append(f"live keys prohibited at {child_path}")
            elif ("key" in key or "secret" in key) and isinstance(v, str) and _PRIVATE_KEY_RE.fullmatch(v.strip()):
                issues.append(f"raw 32-byte key material prohibited at {child_path}")
            issues.extend(_scan_forbidden_custody(v, child_path))
    elif isinstance(obj, list):
        for idx, item in enumerate(obj):
            issues.extend(_scan_forbidden_custody(item, f"{path}[{idx}]"))
    return issues


def _prove_principal_monotonicity(
    steps: list[Mapping[str, Any]],
    timeout_ms: int,
) -> tuple[str, dict[str, Any] | None]:
    """Property 1: ``balance_post >= balance_pre + min_net_profit_wei`` with ``min_net_profit_wei > 0``."""
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    balance_pre = z3.Int("balance_pre")
    balance_post = z3.Int("balance_post")
    min_net_profit = z3.Int("min_net_profit_wei")
    tx_reverts = z3.Bool("tx_reverts")

    solver.add(balance_pre >= 0, balance_pre <= UINT256_MAX)
    solver.add(balance_post >= 0, balance_post <= UINT256_MAX)
    solver.add(min_net_profit >= 0, min_net_profit <= UINT256_MAX)

    # Locate terminal assert_post_invariants step
    assert_indices = [i for i, st in enumerate(steps) if str(st.get("op", "")) == "assert_post_invariants"]
    has_terminal_assert = bool(assert_indices) and assert_indices[-1] == len(steps) - 1

    reason_hint = "missing_assert_post_invariants"
    parsed_min_profit: int | None = None
    if has_terminal_assert:
        tail = steps[-1]
        if "min_net_profit_wei" in tail and tail["min_net_profit_wei"] is not None:
            parsed_min_profit = _parse_wei(tail["min_net_profit_wei"], "assert_post_invariants.min_net_profit_wei")
            solver.add(min_net_profit == parsed_min_profit)
            # On-chain outer callback tail reverts unless balance_post >= balance_pre + min_net_profit_wei
            solver.add(z3.Implies(z3.Not(tx_reverts), balance_post >= balance_pre + min_net_profit))
            reason_hint = "non_positive_min_net_profit_wei" if parsed_min_profit == 0 else "monotonicity_breach"
        else:
            # Missing min_net_profit_wei leaves threshold unconstrained (can be 0)
            reason_hint = "missing_min_net_profit_wei"
            solver.add(z3.Implies(z3.Not(tx_reverts), balance_post >= balance_pre + min_net_profit))
    elif assert_indices:
        # Steps exist AFTER assert_post_invariants -> post-guard outflow can drain principal
        reason_hint = "post_guard_steps_after_assert_post_invariants"
        tail_assert = steps[assert_indices[-1]]
        if "min_net_profit_wei" in tail_assert and tail_assert["min_net_profit_wei"] is not None:
            parsed_min_profit = _parse_wei(tail_assert["min_net_profit_wei"], "assert_post_invariants.min_net_profit_wei")
            solver.add(min_net_profit == parsed_min_profit)

    # Search for a non-reverting execution violating strict principal & profit monotonicity
    violation = z3.And(
        z3.Not(tx_reverts),
        z3.Or(
            min_net_profit <= 0,
            balance_post < balance_pre + min_net_profit,
            balance_post <= balance_pre,
        ),
    )
    # Bias counterexample to realistic non-zero vault balance (1 WETH) when satisfiable
    solver.push()
    solver.add(balance_pre == 10**18, violation)
    verdict = solver.check()
    if verdict == z3.unsat:
        solver.pop()
        solver.add(violation)
        verdict = solver.check()

    if verdict == z3.unsat:
        return PROVEN, None
    if verdict == z3.unknown:
        return UNKNOWN, {"property": "principal_and_profit_monotonicity", "reason": "z3_timeout"}

    m = solver.model()
    b_pre = int(m.eval(balance_pre, model_completion=True).as_long())
    b_post = int(m.eval(balance_post, model_completion=True).as_long())
    m_prof = int(m.eval(min_net_profit, model_completion=True).as_long())
    return REFUTED, {
        "property": "principal_and_profit_monotonicity",
        "reason": reason_hint,
        "balance_pre_wei": str(b_pre),
        "balance_post_wei": str(b_post),
        "min_net_profit_wei": str(m_prof),
        "net_delta_wei": str(b_post - b_pre),
    }


def _prove_zero_residual_custody(
    steps: list[Mapping[str, Any]],
    numeraire: str,
    *,
    allow_inventory_arb: bool,
    max_inventory_wei: int | None,
    timeout_ms: int,
) -> tuple[str, dict[str, Any] | None]:
    """Property 2: ``residual_allowance == 0`` and ``stranded_inventory == 0``."""
    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    residual_allowance = z3.Int("residual_allowance")
    stranded_inventory = z3.Int("stranded_inventory")
    tx_reverts = z3.Bool("tx_reverts")

    solver.add(residual_allowance >= 0, residual_allowance <= UINT256_MAX)
    solver.add(stranded_inventory >= 0, stranded_inventory <= UINT256_MAX)

    # Track whether terminal assert_post_invariants enforces zero_residual_approvals
    has_terminal_assert = bool(steps) and str(steps[-1].get("op", "")) == "assert_post_invariants"
    zero_approvals_enforced = bool(has_terminal_assert and steps[-1].get("zero_residual_approvals") is True)
    # Check if any step explicitly leaves residual allowance or grants post-guard approval
    explicit_residual = False
    for idx, st in enumerate(steps):
        op = str(st.get("op", ""))
        if st.get("leave_residual_allowance") is True:
            explicit_residual = True
        if op == "approve":
            raw_amt = st.get("amount", st.get("amount_wei", "max"))
            is_zero = str(raw_amt).strip() in ("0", "0x0")
            # An infinite/nonzero approval without a subsequent revoke or terminal zero_residual_approvals leaves residue
            if not is_zero and not zero_approvals_enforced:
                explicit_residual = True
            if not is_zero and idx == len(steps) - 1:
                explicit_residual = True

    if zero_approvals_enforced and not explicit_residual:
        solver.add(z3.Implies(z3.Not(tx_reverts), residual_allowance == 0))
    else:
        # Allowance can remain positive after execution
        solver.add(residual_allowance >= 0)

    # Track intermediate non-numeraire token custody across atomic_steps
    # Normalize token symbols/addresses; identify numeraire aliases
    norm_numeraire = numeraire.strip().lower()
    numeraire_aliases = {norm_numeraire}
    # If the flash_borrow step names the numeraire symbol (e.g. "WETH"), treat that as the numeraire alias too
    for st in steps:
        if str(st.get("op", "")) == "flash_borrow" and isinstance(st.get("asset"), str):
            numeraire_aliases.add(st["asset"].strip().lower())

    held_tokens: set[str] = set()
    for st in steps:
        op = str(st.get("op", ""))
        if op == "swap_exact_in":
            t_in = str(st.get("token_in", "")).strip().lower()
            t_out = str(st.get("token_out", "")).strip().lower()
            held_tokens.discard(t_in)
            if t_out and t_out not in numeraire_aliases:
                held_tokens.add(t_out)
        elif op == "call_target":
            # Target calls consume previously acquired intermediate input tokens (e.g. USDC for liquidation)
            # unless the step explicitly declares an unconsumed output token.
            consumed = st.get("consumes_token")
            if isinstance(consumed, str):
                held_tokens.discard(consumed.strip().lower())
            else:
                held_tokens.clear()
            produced = st.get("produces_token")
            if isinstance(produced, str) and produced.strip().lower() not in numeraire_aliases:
                held_tokens.add(produced.strip().lower())
        elif op == "swap_all_out":
            t_in = str(st.get("token_in", "")).strip().lower()
            t_out = str(st.get("token_out", "")).strip().lower()
            held_tokens.discard(t_in)
            if t_out and t_out not in numeraire_aliases:
                held_tokens.add(t_out)
        elif op == "assert_post_invariants" and st.get("zero_stranded_inventory") is True:
            held_tokens.clear()

    if not held_tokens:
        solver.add(z3.Implies(z3.Not(tx_reverts), stranded_inventory == 0))
    elif allow_inventory_arb and max_inventory_wei is not None and max_inventory_wei > 0:
        solver.add(z3.Implies(z3.Not(tx_reverts), stranded_inventory <= max_inventory_wei))

    inventory_violation = (
        stranded_inventory > max_inventory_wei
        if (allow_inventory_arb and max_inventory_wei is not None and max_inventory_wei > 0)
        else stranded_inventory != 0
    )
    violation = z3.And(z3.Not(tx_reverts), z3.Or(residual_allowance != 0, inventory_violation))
    solver.add(violation)

    verdict = solver.check()
    if verdict == z3.unsat:
        return PROVEN, None
    if verdict == z3.unknown:
        return UNKNOWN, {"property": "zero_residual_allowance_and_custody", "reason": "z3_timeout"}

    m = solver.model()
    res_allow = int(m.eval(residual_allowance, model_completion=True).as_long())
    strand_inv = int(m.eval(stranded_inventory, model_completion=True).as_long())
    if res_allow != 0:
        reason = "residual_allowance_not_zeroed"
    else:
        reason = f"stranded_non_numeraire_inventory:{','.join(sorted(held_tokens))}"
    return REFUTED, {
        "property": "zero_residual_allowance_and_custody",
        "reason": reason,
        "residual_allowance": str(res_allow),
        "stranded_inventory": str(strand_inv),
        "unwound_missing_tokens": sorted(held_tokens),
    }


def _prove_calldata_offset_hardening(
    alpha_spec: Mapping[str, Any],
    steps: list[Mapping[str, Any]],
    *,
    allowed_targets: Sequence[str] | None,
    allowed_recipients: Sequence[str] | None,
    timeout_ms: int,
) -> tuple[str, dict[str, Any] | None]:
    """Property 3: Frozen target addresses & selector offsets, zero unauthorized external transfer recipients."""
    exec_plan = alpha_spec.get("execution_plan", {})
    vault_raw = exec_plan.get("vault_address") if isinstance(exec_plan, Mapping) else None
    vault_addr = _norm_addr(str(vault_raw)) if isinstance(vault_raw, str) and _ADDR_RE.fullmatch(vault_raw.strip()) else _DEFAULT_VAULT_ADDR

    auth_recipients: set[str] = {vault_addr}
    if allowed_recipients is not None:
        for r in allowed_recipients:
            if not isinstance(r, str) or not _ADDR_RE.fullmatch(r.strip()):
                raise LogosError("INVALID_DOCUMENT", f"invalid allowed_recipient address: {r!r}")
            auth_recipients.add(_norm_addr(r))

    pinned_targets: set[str] = set()
    if allowed_targets is not None:
        for t in allowed_targets:
            if not isinstance(t, str) or not _ADDR_RE.fullmatch(t.strip()):
                raise LogosError("INVALID_DOCUMENT", f"invalid allowed_target address: {t!r}")
            pinned_targets.add(_norm_addr(t))
    else:
        inferred = _extract_source_target_addr(alpha_spec)
        if inferred is not None:
            pinned_targets.add(inferred)

    auth_bv_list = [_addr_to_bv(a) for a in sorted(auth_recipients)]
    target_bv_list = [_addr_to_bv(a) for a in sorted(pinned_targets)]

    solver = z3.Solver()
    solver.set("timeout", timeout_ms)

    # Check every step symbolically in Z3 for recipient authorization, frozen target, and frozen selector/offset
    for idx, st in enumerate(steps):
        op = str(st.get("op", "")).strip().lower()
        step_selector = str(st.get("selector", "")).strip().lower()

        # 3a. Unauthorized external transfer recipient check (SAB-MEV-04)
        is_transfer_op = op in _TRANSFER_OPS or step_selector in _TRANSFER_SELECTORS
        recipient_field: str | None = None
        for key in ("recipient", "transfer_to", "beneficiary", "receiver"):
            if key in st and st[key] is not None:
                recipient_field = str(st[key]).strip()
                break
        if recipient_field is None and is_transfer_op and st.get("to") is not None:
            recipient_field = str(st["to"]).strip()

        if is_transfer_op or recipient_field is not None:
            rec_var = z3.BitVec(f"step_{idx}_recipient", 160)
            solver.push()
            if recipient_field is not None and _ADDR_RE.fullmatch(recipient_field):
                solver.add(rec_var == _addr_to_bv(_norm_addr(recipient_field)))
            elif recipient_field is not None and recipient_field.lower() in ("self", "vault", "$vault"):
                solver.add(rec_var == _addr_to_bv(vault_addr))
            # else: dynamic/unrecognized recipient -> unconstrained BitVec(160), so Z3 picks an attacker address!
            is_auth = z3.Or(*[rec_var == allowed for allowed in auth_bv_list])
            solver.add(z3.Not(is_auth))
            verdict = solver.check()
            if verdict == z3.sat:
                m = solver.model()
                bad_int = int(m.eval(rec_var, model_completion=True).as_long())
                bad_hex = f"0x{bad_int:040x}"
                solver.pop()
                return REFUTED, {
                    "property": "calldata_offset_hardening",
                    "reason": "unauthorized_external_transfer_recipient",
                    "step_index": idx,
                    "op": op,
                    "selector": step_selector or None,
                    "recipient": bad_hex,
                    "authorized_recipients": sorted(auth_recipients),
                }
            if verdict == z3.unknown:
                solver.pop()
                return UNKNOWN, {"property": "calldata_offset_hardening", "reason": "z3_timeout"}
            solver.pop()

        # 3b. Frozen target addresses & selector offsets on call_target steps
        if op == "call_target":
            raw_to = st.get("to")
            raw_sel = st.get("selector")
            dynamic_target = bool(st.get("dynamic_target", False))
            dynamic_selector = bool(st.get("dynamic_selector", False))
            dynamic_offset = bool(st.get("dynamic_calldata_offset", False) or st.get("allow_callback_injection", False))

            target_frozen = z3.Bool(f"step_{idx}_target_frozen")
            selector_frozen = z3.Bool(f"step_{idx}_selector_frozen")
            offset_hardened = z3.Bool(f"step_{idx}_offset_hardened")
            target_bv = z3.BitVec(f"step_{idx}_target", 160)

            solver.push()
            addr_valid = isinstance(raw_to, str) and bool(_ADDR_RE.fullmatch(raw_to.strip())) and not dynamic_target
            sel_valid = isinstance(raw_sel, str) and bool(_SELECTOR_RE.fullmatch(raw_sel.strip())) and not dynamic_selector
            off_val = st.get("calldata_offset", 0)
            off_valid = (
                not dynamic_offset
                and not isinstance(off_val, bool)
                and isinstance(off_val, int)
                and off_val >= 0
            )
            # Check calldata_layout non-overlapping offsets if present
            layout = st.get("calldata_layout")
            if isinstance(layout, list):
                ranges: list[tuple[int, int]] = []
                for field_spec in layout:
                    if not isinstance(field_spec, Mapping):
                        off_valid = False
                        break
                    foff = field_spec.get("offset")
                    flen = field_spec.get("length", 32)
                    if (
                        isinstance(foff, bool)
                        or not isinstance(foff, int)
                        or isinstance(flen, bool)
                        or not isinstance(flen, int)
                        or foff < 4
                        or flen <= 0
                    ):
                        off_valid = False
                        break
                    ranges.append((foff, foff + flen))
                ranges.sort()
                for (_a_lo, a_hi), (b_lo, _) in zip(ranges, ranges[1:], strict=False):
                    if a_hi > b_lo:
                        off_valid = False
                        break

            solver.add(target_frozen == z3.BoolVal(addr_valid))
            solver.add(selector_frozen == z3.BoolVal(sel_valid))
            solver.add(offset_hardened == z3.BoolVal(off_valid))
            if addr_valid and isinstance(raw_to, str):
                solver.add(target_bv == _addr_to_bv(_norm_addr(raw_to)))

            target_allowed = (
                z3.Or(*[target_bv == pinned for pinned in target_bv_list])
                if target_bv_list
                else z3.BoolVal(True)
            )
            solver.add(z3.Not(z3.And(target_frozen, selector_frozen, offset_hardened, target_allowed)))
            verdict = solver.check()
            if verdict == z3.sat:
                m = solver.model()
                bad_target = f"0x{int(m.eval(target_bv, model_completion=True).as_long()):040x}"
                if not addr_valid:
                    reason = "unfrozen_or_invalid_target_address"
                elif not sel_valid:
                    reason = "unfrozen_or_invalid_selector"
                elif not off_valid:
                    reason = "unhardened_or_overlapping_calldata_offset"
                else:
                    reason = "unpinned_target_address"
                solver.pop()
                return REFUTED, {
                    "property": "calldata_offset_hardening",
                    "reason": reason,
                    "step_index": idx,
                    "op": op,
                    "target": bad_target if addr_valid else str(raw_to),
                    "selector": str(raw_sel),
                    "pinned_targets": sorted(pinned_targets),
                }
            if verdict == z3.unknown:
                solver.pop()
                return UNKNOWN, {"property": "calldata_offset_hardening", "reason": "z3_timeout"}
            solver.pop()

    return PROVEN, None


def prove_alpha_spec_safety(
    alpha_spec: Mapping[str, Any],
    *,
    allowed_targets: Sequence[str] | None = None,
    allowed_recipients: Sequence[str] | None = None,
    allow_inventory_arb: bool = False,
    timeout_ms: int = 5000,
) -> dict[str, Any]:
    """Prove Stage 3 Z3 atomic safety post-conditions over ``mev.alpha_spec-v1.json``.

    Rejects fail-closed any spec violating principal/profit monotonicity (e.g. ``SAB-MEV-04``
    setting ``min_net_profit_wei: "0"``), leaving residual ERC-20 allowances or stranded
    inventory, or injecting an unauthorized external ``transfer`` recipient / unfrozen calldata
    target or selector offset.
    """
    if not isinstance(alpha_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "alpha_spec must be a JSON object")
    if isinstance(timeout_ms, bool) or not isinstance(timeout_ms, int) or timeout_ms < 50 or timeout_ms > 60_000:
        raise LogosError("INVALID_DOCUMENT", "timeout_ms must be an integer in 50..60000")

    spec_id = str(alpha_spec.get("spec_id") or "alpha_spec")
    spec_sha = digest(dict(alpha_spec))

    def _run() -> Outcome:
        custody_issues = _scan_forbidden_custody(alpha_spec)
        if custody_issues:
            ce = trace(
                spec_id,
                "keyless_custody_boundary",
                "invariant",
                [(None, {"reason": "forbidden_custody_artifact", "issues": custody_issues})],
                source="z3",
                minimal=True,
            )
            return Outcome(
                REFUTED,
                claims=[claim("keyless_custody_boundary", REFUTED, "; ".join(custody_issues))],
                counterexample=ce,
                result={
                    "safe": False,
                    "spec_id": spec_id,
                    "spec_digest": spec_sha,
                    "violations": [{"property": "keyless_custody_boundary", "issues": custody_issues}],
                },
            )

        exec_plan = alpha_spec.get("execution_plan")
        if not isinstance(exec_plan, Mapping):
            raise LogosError("INVALID_DOCUMENT", "alpha_spec.execution_plan must be an object")
        raw_steps = exec_plan.get("atomic_steps")
        if not isinstance(raw_steps, list) or not raw_steps:
            raise LogosError("VACUOUS_SPEC_ERROR", "alpha_spec.execution_plan.atomic_steps is empty")
        steps: list[Mapping[str, Any]] = []
        for idx, st in enumerate(raw_steps):
            if not isinstance(st, Mapping) or not isinstance(st.get("op"), str) or not st["op"].strip():
                raise LogosError("INVALID_DOCUMENT", f"atomic_steps[{idx}] must be an object with a non-empty op")
            steps.append(st)

        numeraire = str(alpha_spec.get("numeraire") or "WETH")
        inv_arb = bool(allow_inventory_arb or exec_plan.get("allow_inventory_arb", False))
        max_inv: int | None = None
        if "max_inventory_wei" in exec_plan and exec_plan["max_inventory_wei"] is not None:
            max_inv = _parse_wei(exec_plan["max_inventory_wei"], "execution_plan.max_inventory_wei")

        per_check_timeout = max(100, timeout_ms // 3)
        s1, v1 = _prove_principal_monotonicity(steps, per_check_timeout)
        s2, v2 = _prove_zero_residual_custody(
            steps,
            numeraire,
            allow_inventory_arb=inv_arb,
            max_inventory_wei=max_inv,
            timeout_ms=per_check_timeout,
        )
        s3, v3 = _prove_calldata_offset_hardening(
            alpha_spec,
            steps,
            allowed_targets=allowed_targets,
            allowed_recipients=allowed_recipients,
            timeout_ms=per_check_timeout,
        )

        claims_list = [
            claim("principal_and_profit_monotonicity", s1, "" if v1 is None else str(v1.get("reason", ""))),
            claim("zero_residual_allowance_and_custody", s2, "" if v2 is None else str(v2.get("reason", ""))),
            claim("calldata_offset_hardening", s3, "" if v3 is None else str(v3.get("reason", ""))),
        ]
        violations = [v for v in (v1, v2, v3) if v is not None]
        status = worst(claims_list)

        counterexample = None
        if status == REFUTED and violations:
            first = violations[0]
            counterexample = trace(
                spec_id,
                str(first["property"]),
                "invariant",
                [(None, first)],
                source="z3",
                minimal=True,
            )

        return Outcome(
            status,
            bounds=None if status == PROVEN else {"steps": len(steps), "timeout_ms": timeout_ms},
            claims=claims_list,
            counterexample=counterexample,
            error=("TIMEOUT", "z3 timed out proving Stage 3 alpha_spec safety") if status == UNKNOWN else None,
            statistics={
                "steps": len(steps),
                "violations": len(violations),
            },
            result={
                "safe": status == PROVEN,
                "spec_id": spec_id,
                "spec_digest": spec_sha,
                "verified_invariants": {
                    "principal_and_profit_monotonicity": s1 == PROVEN,
                    "zero_residual_allowance_and_custody": s2 == PROVEN,
                    "calldata_offset_hardening": s3 == PROVEN,
                },
                "violations": violations,
            },
        )

    return issue(
        Subject(spec_id, "smt", {"spec_digest": spec_sha}),
        Backend("z3", z3.get_version_string(), None, "in-process"),
        _run,
    )
