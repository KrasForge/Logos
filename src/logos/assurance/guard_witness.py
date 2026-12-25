"""Z3 guard-witness seed synthesis for blocking branch/checksum/magic-header guards (BASANOS-239).

Solves blocking predicates reported by coverage-blocker diagnosis (magic headers, XOR/sum/CRC8/
CRC16-CCITT/CRC32 checksums, integer/bitvector branch guards, and validated SMT-LIB 2 constraints)
and emits concrete satisfying seed inputs to lift coverage past ``LOW_COVERAGE_HANDLER``.
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any

import z3

from ..contracts import LogosError
from ..counterexample import trace
from ..receipt import PROVEN, REFUTED, UNKNOWN, Backend, Outcome, Subject, claim, issue
from ..runners import smt
from ..runners.process import Limits

_MAX_BYTES_LENGTH = 4096


def _as_bv(expr: Any, bits: int) -> Any:
    if isinstance(expr, bool):
        return z3.BitVecVal(1 if expr else 0, bits)
    if isinstance(expr, int):
        return z3.BitVecVal(expr, bits)
    if z3.is_bv(expr):
        size = int(expr.size())
        if size == bits:
            return expr
        if size < bits:
            return z3.ZeroExt(bits - size, expr)
        return z3.Extract(bits - 1, 0, expr)
    raise LogosError("INVALID_DOCUMENT", f"expected bitvector or integer literal, got {type(expr).__name__}")


def _align_numeric(left: Any, right: Any) -> tuple[Any, Any, bool]:
    """Align a pair of numeric expressions (Int or BitVec) to a common Z3 sort.

    Returns ``(left_expr, right_expr, is_bitvec)``.
    """
    left_bv = z3.is_bv(left)
    right_bv = z3.is_bv(right)
    if left_bv or right_bv:
        bits = max(int(left.size()) if left_bv else 0, int(right.size()) if right_bv else 0)
        return _as_bv(left, bits), _as_bv(right, bits), True
    l_val = z3.IntVal(left) if isinstance(left, int) and not isinstance(left, bool) else left
    r_val = z3.IntVal(right) if isinstance(right, int) and not isinstance(right, bool) else right
    return l_val, r_val, False


def _concat_bytes(byte_vars: Sequence[Any], offset: int, width: int, *, little_endian: bool) -> Any:
    if offset < 0 or offset + width > len(byte_vars):
        raise LogosError("INVALID_DOCUMENT", f"byte slice [{offset}:{offset + width}] out of bounds for length {len(byte_vars)}")
    chunk = list(byte_vars[offset : offset + width])
    if little_endian:
        chunk.reverse()
    if len(chunk) == 1:
        return chunk[0]
    return z3.Concat(*chunk)


def _z3_crc8(data_bytes: Sequence[Any], *, poly: int = 0x07, init: int = 0x00) -> Any:
    crc: Any = z3.BitVecVal(init & 0xFF, 8)
    poly_bv = z3.BitVecVal(poly & 0xFF, 8)
    for byte in data_bytes:
        crc = crc ^ byte
        for _ in range(8):
            msb = z3.Extract(7, 7, crc)
            mask = -z3.ZeroExt(7, msb)
            crc = (crc << 1) ^ (mask & poly_bv)
    return crc


def _z3_crc16_ccitt(data_bytes: Sequence[Any], *, poly: int = 0x1021, init: int = 0xFFFF) -> Any:
    crc: Any = z3.BitVecVal(init & 0xFFFF, 16)
    poly_bv = z3.BitVecVal(poly & 0xFFFF, 16)
    for byte in data_bytes:
        crc = crc ^ (z3.ZeroExt(8, byte) << 8)
        for _ in range(8):
            msb = z3.Extract(15, 15, crc)
            mask = -z3.ZeroExt(15, msb)
            crc = (crc << 1) ^ (mask & poly_bv)
    return crc


def _z3_crc32(data_bytes: Sequence[Any], *, poly: int = 0xEDB88320, init: int = 0xFFFFFFFF, xor_out: int = 0xFFFFFFFF) -> Any:
    """IEEE 802.3 CRC32 over symbolic 8-bit BitVec bytes (bit-exact with ``zlib.crc32``)."""
    crc: Any = z3.BitVecVal(init & 0xFFFFFFFF, 32)
    poly_bv = z3.BitVecVal(poly & 0xFFFFFFFF, 32)
    for byte in data_bytes:
        crc = crc ^ z3.ZeroExt(24, byte)
        for _ in range(8):
            lsb = z3.Extract(0, 0, crc)
            mask = -z3.ZeroExt(31, lsb)
            crc = z3.LShR(crc, 1) ^ (mask & poly_bv)
    return crc ^ z3.BitVecVal(xor_out & 0xFFFFFFFF, 32)


class _GuardEnv:
    def __init__(self, inputs_spec: Mapping[str, Any]) -> None:
        self.scalars: dict[str, Any] = {}
        self.bytes_vars: dict[str, list[Any]] = {}
        self.kinds: dict[str, str] = {}
        self.signed_bv: dict[str, bool] = {}
        self.domain_constraints: list[Any] = []

        for name, spec in inputs_spec.items():
            if not isinstance(name, str) or not name:
                raise LogosError("INVALID_DOCUMENT", "input variable names must be non-empty strings")
            if not isinstance(spec, Mapping):
                raise LogosError("INVALID_DOCUMENT", f"input {name!r} spec must be an object")
            kind = spec.get("type")
            if kind == "int":
                var = z3.Int(name)
                self.scalars[name] = var
                self.kinds[name] = "int"
                if "min" in spec:
                    self.domain_constraints.append(var >= int(spec["min"]))
                if "max" in spec:
                    self.domain_constraints.append(var <= int(spec["max"]))
            elif kind in ("bv", "bitvec"):
                bits = spec.get("bits", 32)
                if isinstance(bits, bool) or not isinstance(bits, int) or bits < 1 or bits > 256:
                    raise LogosError("INVALID_DOCUMENT", f"input {name!r} bitvec bits must be in 1..256")
                signed = bool(spec.get("signed", False))
                var = z3.BitVec(name, bits)
                self.scalars[name] = var
                self.kinds[name] = "bv"
                self.signed_bv[name] = signed
                if "min" in spec:
                    lo = z3.BitVecVal(int(spec["min"]), bits)
                    self.domain_constraints.append((var >= lo) if signed else z3.UGE(var, lo))
                if "max" in spec:
                    hi = z3.BitVecVal(int(spec["max"]), bits)
                    self.domain_constraints.append((var <= hi) if signed else z3.ULE(var, hi))
            elif kind == "bytes":
                length = spec.get("length")
                if isinstance(length, bool) or not isinstance(length, int) or length < 1 or length > _MAX_BYTES_LENGTH:
                    raise LogosError("INVALID_DOCUMENT", f"bytes input {name!r} requires integer length in 1..{_MAX_BYTES_LENGTH}")
                self.bytes_vars[name] = [z3.BitVec(f"{name}[{i}]", 8) for i in range(length)]
                self.kinds[name] = "bytes"
            elif kind == "bool":
                self.scalars[name] = z3.Bool(name)
                self.kinds[name] = "bool"
            elif kind == "string":
                var = z3.String(name)
                self.scalars[name] = var
                self.kinds[name] = "string"
                if "min_len" in spec:
                    self.domain_constraints.append(z3.Length(var) >= int(spec["min_len"]))
                if "max_len" in spec:
                    self.domain_constraints.append(z3.Length(var) <= int(spec["max_len"]))
            else:
                raise LogosError("INVALID_DOCUMENT", f"unsupported input type {kind!r} for {name!r}")

    def compile_expr(self, expr: Any) -> Any:
        if isinstance(expr, bool):
            return z3.BoolVal(expr)
        if isinstance(expr, int):
            return expr
        if isinstance(expr, str):
            return z3.StringVal(expr)
        if not isinstance(expr, Mapping):
            raise LogosError("INVALID_DOCUMENT", f"unsupported guard expression: {expr!r}")
        if "var" in expr:
            name = expr["var"]
            if name not in self.scalars:
                raise LogosError("INVALID_DOCUMENT", f"unknown scalar input {name!r}")
            return self.scalars[name]
        op = expr.get("op")
        args = expr.get("args", [])
        if not isinstance(op, str):
            raise LogosError("INVALID_DOCUMENT", f"guard expression missing string op: {expr!r}")

        if op == "byte_at":
            if len(args) != 2 or not isinstance(args[0], str) or not isinstance(args[1], int):
                raise LogosError("INVALID_DOCUMENT", "byte_at requires [bytes_input_name, int_index]")
            return _concat_bytes(self._bytes_input(args[0]), args[1], 1, little_endian=False)
        if op in ("u16_be", "u16_le", "u32_be", "u32_le", "u64_be", "u64_le"):
            if len(args) != 2 or not isinstance(args[0], str) or not isinstance(args[1], int):
                raise LogosError("INVALID_DOCUMENT", f"{op} requires [bytes_input_name, int_offset]")
            width = {"16": 2, "32": 4, "64": 8}[op[1:3]]
            return _concat_bytes(self._bytes_input(args[0]), args[1], width, little_endian=op.endswith("_le"))
        if op == "extract":
            high, low = expr.get("high"), expr.get("low")
            target = expr.get("arg") if "arg" in expr else (args[0] if args else None)
            if not isinstance(high, int) or not isinstance(low, int) or target is None:
                raise LogosError("INVALID_DOCUMENT", "extract requires integer high, low, and arg")
            return z3.Extract(high, low, self.compile_expr(target))
        if op == "concat":
            compiled = [self.compile_expr(a) for a in args]
            if not compiled:
                raise LogosError("INVALID_DOCUMENT", "concat requires at least one argument")
            return compiled[0] if len(compiled) == 1 else z3.Concat(*compiled)
        if op == "len":
            if len(args) != 1:
                raise LogosError("INVALID_DOCUMENT", "len takes 1 argument")
            if isinstance(args[0], str) and args[0] in self.bytes_vars:
                return len(self.bytes_vars[args[0]])
            return z3.Length(self.compile_expr(args[0]))

        if op == "and":
            return z3.And(*[self.compile_expr(a) for a in args])
        if op == "or":
            return z3.Or(*[self.compile_expr(a) for a in args])
        if op == "not":
            if len(args) != 1:
                raise LogosError("INVALID_DOCUMENT", "not takes 1 argument")
            return z3.Not(self.compile_expr(args[0]))
        if op == "=>":
            if len(args) != 2:
                raise LogosError("INVALID_DOCUMENT", "=> takes 2 arguments")
            return z3.Implies(self.compile_expr(args[0]), self.compile_expr(args[1]))
        if op == "ite":
            if len(args) != 3:
                raise LogosError("INVALID_DOCUMENT", "ite takes 3 arguments")
            cond = self.compile_expr(args[0])
            then_v, else_v, _ = _align_numeric(self.compile_expr(args[1]), self.compile_expr(args[2]))
            return z3.If(cond, then_v, else_v)
        if op == "~":
            if len(args) != 1:
                raise LogosError("INVALID_DOCUMENT", "~ takes 1 argument")
            return ~self.compile_expr(args[0])

        if len(args) != 2:
            raise LogosError("INVALID_DOCUMENT", f"operator {op!r} takes 2 arguments")
        left_raw, right_raw = self.compile_expr(args[0]), self.compile_expr(args[1])
        if op in ("==", "!="):
            if z3.is_bv(left_raw) or z3.is_bv(right_raw):
                left, right, _ = _align_numeric(left_raw, right_raw)
            else:
                left, right = left_raw, right_raw
            return (left == right) if op == "==" else (left != right)

        left, right, is_bv = _align_numeric(left_raw, right_raw)
        if op == "+":
            return left + right
        if op == "-":
            return left - right
        if op == "*":
            return left * right
        if op == "div":
            return left / right
        if op == "mod":
            return (left % right) if not is_bv else z3.SRem(left, right)
        if op == "udiv":
            return z3.UDiv(left, right)
        if op == "urem":
            return z3.URem(left, right)
        if op == "&":
            return left & right
        if op == "|":
            return left | right
        if op == "^":
            return left ^ right
        if op == "<<":
            return left << right
        if op == ">>":
            return left >> right
        if op == "lshr":
            return z3.LShR(left, right)
        if op == "<":
            return left < right
        if op == "<=":
            return left <= right
        if op == ">":
            return left > right
        if op == ">=":
            return left >= right
        if op == "u<":
            return z3.ULT(left, right)
        if op == "u<=":
            return z3.ULE(left, right)
        if op == "u>":
            return z3.UGT(left, right)
        if op == "u>=":
            return z3.UGE(left, right)
        raise LogosError("INVALID_DOCUMENT", f"unsupported guard operator {op!r}")

    def _bytes_input(self, name: str) -> list[Any]:
        if name not in self.bytes_vars:
            raise LogosError("INVALID_DOCUMENT", f"unknown bytes input {name!r}")
        return self.bytes_vars[name]

    def compile_guard(self, guard: Mapping[str, Any]) -> Any:
        kind = guard.get("kind")
        if kind == "magic_header":
            buf_name = guard.get("input")
            if not isinstance(buf_name, str):
                raise LogosError("INVALID_DOCUMENT", "magic_header requires string `input`")
            buf = self._bytes_input(buf_name)
            offset = guard.get("offset", 0)
            if isinstance(offset, bool) or not isinstance(offset, int) or offset < 0:
                raise LogosError("INVALID_DOCUMENT", "magic_header offset must be a non-negative integer")
            if "magic_hex" in guard:
                try:
                    magic = bytes.fromhex(str(guard["magic_hex"]))
                except ValueError as err:
                    raise LogosError("INVALID_DOCUMENT", f"invalid magic_hex: {err}") from err
            elif "magic_ascii" in guard:
                magic = str(guard["magic_ascii"]).encode("utf-8")
            elif "magic_bytes" in guard:
                raw_b = guard["magic_bytes"]
                if not isinstance(raw_b, list) or any(not isinstance(b, int) or not 0 <= b <= 255 for b in raw_b):
                    raise LogosError("INVALID_DOCUMENT", "magic_bytes must be a list of integers 0..255")
                magic = bytes(raw_b)
            else:
                raise LogosError("INVALID_DOCUMENT", "magic_header requires magic_hex, magic_ascii, or magic_bytes")
            if not magic or offset + len(magic) > len(buf):
                raise LogosError("INVALID_DOCUMENT", f"magic_header of length {len(magic)} at offset {offset} exceeds buffer length {len(buf)}")
            return z3.And(*[buf[offset + i] == z3.BitVecVal(val, 8) for i, val in enumerate(magic)])

        if kind == "checksum":
            buf_name = guard.get("input")
            if not isinstance(buf_name, str):
                raise LogosError("INVALID_DOCUMENT", "checksum guard requires string `input`")
            buf = self._bytes_input(buf_name)
            alg = str(guard.get("algorithm", "")).lower()
            data_range = guard.get("data_range")
            if not isinstance(data_range, list) or len(data_range) != 2 or not all(isinstance(x, int) for x in data_range):
                raise LogosError("INVALID_DOCUMENT", "checksum guard requires data_range: [start, end]")
            start, end = data_range
            if start < 0 or end <= start or end > len(buf):
                raise LogosError("INVALID_DOCUMENT", f"invalid checksum data_range [{start}, {end}) for length {len(buf)}")
            slice_bytes = buf[start:end]

            if alg == "xor":
                computed: Any = z3.BitVecVal(0, 8)
                for b in slice_bytes:
                    computed = computed ^ b
                width, little_endian = 1, False
            elif alg == "sum8":
                computed = z3.BitVecVal(0, 8)
                for b in slice_bytes:
                    computed = computed + b
                width, little_endian = 1, False
            elif alg in ("sum16_be", "sum16_le"):
                computed = z3.BitVecVal(0, 16)
                for b in slice_bytes:
                    computed = computed + z3.ZeroExt(8, b)
                width, little_endian = 2, alg.endswith("_le")
            elif alg in ("sum32_be", "sum32_le"):
                computed = z3.BitVecVal(0, 32)
                for b in slice_bytes:
                    computed = computed + z3.ZeroExt(24, b)
                width, little_endian = 4, alg.endswith("_le")
            elif alg == "crc8":
                computed = _z3_crc8(slice_bytes, poly=int(guard.get("poly", 0x07)), init=int(guard.get("init", 0x00)))
                width, little_endian = 1, False
            elif alg == "crc16_ccitt":
                computed = _z3_crc16_ccitt(slice_bytes, poly=int(guard.get("poly", 0x1021)), init=int(guard.get("init", 0xFFFF)))
                width, little_endian = 2, str(guard.get("endian", "big")).lower() == "little"
            elif alg == "crc32":
                computed = _z3_crc32(slice_bytes)
                width, little_endian = 4, str(guard.get("endian", "big")).lower() == "little"
            else:
                raise LogosError("INVALID_DOCUMENT", f"unsupported checksum algorithm {alg!r}")

            if "target_offset" in guard:
                target_off = guard["target_offset"]
                if isinstance(target_off, bool) or not isinstance(target_off, int):
                    raise LogosError("INVALID_DOCUMENT", "target_offset must be an integer")
                endian_override = guard.get("endian")
                if isinstance(endian_override, str):
                    little_endian = endian_override.lower() == "little"
                expected_expr = _concat_bytes(buf, target_off, width, little_endian=little_endian)
            elif "target_var" in guard:
                tvar = guard["target_var"]
                if not isinstance(tvar, str) or tvar not in self.scalars:
                    raise LogosError("INVALID_DOCUMENT", f"unknown checksum target_var {tvar!r}")
                expected_expr = _as_bv(self.scalars[tvar], width * 8)
            elif "expected" in guard:
                expected_expr = z3.BitVecVal(int(guard["expected"]), width * 8)
            else:
                raise LogosError("INVALID_DOCUMENT", "checksum guard requires target_offset, target_var, or expected")
            return computed == expected_expr

        if kind in ("expr", "branch"):
            if "expr" not in guard:
                raise LogosError("INVALID_DOCUMENT", f"{kind} guard requires `expr`")
            return self.compile_expr(guard["expr"])

        if kind == "smt2":
            text = guard.get("smt2")
            if not isinstance(text, str) or not text.strip():
                raise LogosError("INVALID_DOCUMENT", "smt2 guard requires non-empty `smt2` string")
            smt.commands(text)
            assertions = list(z3.parse_smt2_string(text, decls={k: v for k, v in self.scalars.items()}))
            return z3.And(*assertions) if assertions else z3.BoolVal(True)

        if kind is None and ("op" in guard or "var" in guard):
            return self.compile_expr(guard)

        raise LogosError("INVALID_DOCUMENT", f"unsupported guard kind {kind!r}")


def _extract_witness(env: _GuardEnv, model: z3.ModelRef) -> tuple[dict[str, Any], dict[str, str], dict[str, list[int]]]:
    witness: dict[str, Any] = {}
    seed_hex: dict[str, str] = {}
    seed_bytes: dict[str, list[int]] = {}

    for name in sorted(env.scalars):
        var = env.scalars[name]
        kind = env.kinds[name]
        val = model.eval(var, model_completion=True)
        if kind == "int":
            witness[name] = int(val.as_long()) if z3.is_int_value(val) else 0
        elif kind == "bv":
            if z3.is_bv_value(val):
                witness[name] = int(val.as_signed_long()) if env.signed_bv.get(name) else int(val.as_long())
            else:
                witness[name] = 0
        elif kind == "bool":
            witness[name] = z3.is_true(val)
        elif kind == "string":
            witness[name] = val.as_string() if z3.is_string_value(val) else ""

    for name in sorted(env.bytes_vars):
        concrete: list[int] = []
        for byte_var in env.bytes_vars[name]:
            val = model.eval(byte_var, model_completion=True)
            concrete.append(int(val.as_long()) if z3.is_bv_value(val) else 0)
        hex_str = bytes(concrete).hex()
        witness[name] = hex_str
        seed_hex[name] = hex_str
        seed_bytes[name] = concrete

    return witness, seed_hex, seed_bytes


def synthesize_guard_witness(
    predicate_spec: Mapping[str, Any],
    *,
    limits: Limits = Limits(),  # noqa: B008
) -> dict[str, Any]:
    """Synthesize concrete seed values satisfying blocking branch/checksum/magic-header guards via Z3."""
    if not isinstance(predicate_spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "predicate_spec must be an object")
    spec_name = str(predicate_spec.get("name") or "guard_witness")

    def _run() -> Outcome:
        raw_inputs = predicate_spec.get("inputs") if "inputs" in predicate_spec else predicate_spec.get("variables")
        if not isinstance(raw_inputs, Mapping) or not raw_inputs:
            raise LogosError("VACUOUS_SPEC_ERROR", "predicate_spec must declare at least one input variable")
        raw_guards = (
            predicate_spec.get("guards")
            if "guards" in predicate_spec
            else predicate_spec.get("constraints")
            if "constraints" in predicate_spec
            else predicate_spec.get("predicates")
        )
        if not isinstance(raw_guards, list) or not raw_guards:
            raise LogosError("VACUOUS_SPEC_ERROR", "predicate_spec must declare at least one guard constraint")

        env = _GuardEnv(raw_inputs)
        compiled_guards = [env.compile_guard(g) for g in raw_guards]

        solver = z3.Solver()
        solver.set("timeout", max(100, int(limits.seconds * 1000)))
        solver.add(*env.domain_constraints)
        solver.add(*compiled_guards)

        verdict = solver.check()
        if verdict == z3.sat:
            witness, seed_hex, seed_bytes = _extract_witness(env, solver.model())
            return Outcome(
                PROVEN,
                bounds=None,
                claims=[claim("guard_satisfiable", PROVEN)],
                statistics={"inputs": len(raw_inputs), "guards": len(raw_guards)},
                result={
                    "satisfiable": True,
                    "witness": witness,
                    "seed_bytes_hex": seed_hex,
                    "seed_bytes": seed_bytes,
                },
            )
        if verdict == z3.unsat:
            ce = trace(
                spec_name,
                "guard_satisfiable",
                "unreachable",
                [(None, {"guards": len(raw_guards), "why": "guard constraints are mutually unsatisfiable"})],
                source="z3",
                minimal=True,
            )
            return Outcome(
                REFUTED,
                bounds=None,
                claims=[claim("guard_satisfiable", REFUTED, "guard constraints are unsatisfiable")],
                counterexample=ce,
                statistics={"inputs": len(raw_inputs), "guards": len(raw_guards)},
                result={"satisfiable": False, "witness": None, "seed_bytes_hex": {}, "seed_bytes": {}},
            )
        return Outcome(
            UNKNOWN,
            bounds=None,
            claims=[claim("guard_satisfiable", UNKNOWN, "z3 timed out")],
            error=("TIMEOUT", "z3 did not decide guard satisfiability within time limit"),
            statistics={"inputs": len(raw_inputs), "guards": len(raw_guards)},
            result={"satisfiable": None, "witness": None, "seed_bytes_hex": {}, "seed_bytes": {}},
        )

    return issue(
        Subject(spec_name, "smt", dict(predicate_spec)),
        Backend("z3", z3.get_version_string(), None, "in-process"),
        _run,
    )
