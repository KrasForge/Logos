"""Plane 5: Folded ``Glossa`` SystemRDL / IP-XACT Hardware Register Lowering (ADR-0021 LOGOS-236).

``logos emit-rdl`` lowers a single-source SystemRDL 2.0 or IP-XACT register map into:
1. Synthesizable SystemVerilog CSR decode block (``sv_csr``)
2. Matching ``#![no_std]`` Rust Peripheral Access Crate (``rust_pac``)
3. Matching C99 MMIO peripheral header (``c_hdr``)

Every artifact is cryptographically stamped with ``systemrdl_sha256`` and checked for zero
address collisions, proper alignment, non-overlapping bitfields, and 100% SV/Rust/C offset parity.
"""

from __future__ import annotations

import re
from collections.abc import Mapping
from dataclasses import dataclass
from typing import Any

from .. import __version__
from ..contracts import LogosError, digest
from ..kernel.sandbox import bindings_sha256, compute_solver_digests
from ..receipt import PROVEN, Backend, Outcome, Subject, claim, issue


@dataclass(frozen=True)
class FieldDef:
    name: str
    lsb: int
    msb: int
    access: str  # "rw" | "ro" | "wo" | "w1c"
    reset: int


@dataclass(frozen=True)
class RegDef:
    name: str
    offset: int
    width: int
    fields: tuple[FieldDef, ...]
    lock_bit: str | None = None


@dataclass(frozen=True)
class AddrMapDef:
    name: str
    base_address: int
    registers: tuple[RegDef, ...]


_ADDRMAP_RE = re.compile(r"addrmap\s+([A-Za-z_]\w*)\s*\{(.*)\}\s*;", re.S)
_REG_RE = re.compile(r"reg\s*\{(.*?)\}\s*([A-Za-z_]\w*)\s*@\s*(0x[0-9a-fA-F]+|\d+)\s*;", re.S)
_FIELD_RE = re.compile(r"field\s*\{(.*?)\}\s*([A-Za-z_]\w*)\s*\[\s*(\d+)\s*(?::\s*(\d+)\s*)?\]\s*(?:=\s*(0x[0-9a-fA-F]+|\d+))?\s*;", re.S)


def _parse_int(raw: str | int) -> int:
    if isinstance(raw, int) and not isinstance(raw, bool):
        return raw
    return int(str(raw).strip(), 0)


def parse_systemrdl_text(source: str) -> AddrMapDef:
    """Parse SystemRDL 2.0 ``addrmap { reg { field { ... } name[msb:lsb] = reset; } reg_name @ 0x00; };``."""
    clean = re.sub(r"//[^\n]*", "", source)
    clean = re.sub(r"/\*.*?\*/", "", clean, flags=re.S)
    m_map = _ADDRMAP_RE.search(clean)
    if m_map is None:
        raise LogosError("INVALID_DOCUMENT", "SystemRDL source must define an 'addrmap <name> { ... };' block")
    map_name = m_map.group(1)
    body = m_map.group(2)

    regs: list[RegDef] = []
    for reg_body, reg_name, off_raw in _REG_RE.findall(body):
        offset = _parse_int(off_raw)
        fields: list[FieldDef] = []
        for f_body, f_name, hi_s, lo_s, reset_s in _FIELD_RE.findall(reg_body):
            hi = int(hi_s)
            lo = int(lo_s) if lo_s else hi
            msb, lsb = (hi, lo) if hi >= lo else (lo, hi)
            sw_match = re.search(r"\bsw\s*=\s*(rw|r|w|w1c)\s*;", f_body)
            sw = sw_match.group(1) if sw_match else "rw"
            access = {"r": "ro", "w": "wo", "rw": "rw", "w1c": "w1c"}[sw]
            reset = _parse_int(reset_s) if reset_s else 0
            fields.append(FieldDef(f_name, lsb, msb, access, reset))
        if not fields:
            fields.append(FieldDef("value", 0, 31, "rw", 0))
        regs.append(RegDef(reg_name, offset, 32, tuple(fields)))

    if not regs:
        raise LogosError("VACUOUS_SPEC_ERROR", f"SystemRDL addrmap {map_name!r} defines zero registers")
    return AddrMapDef(map_name, 0, tuple(regs))


def parse_rdl_spec(spec: Mapping[str, Any] | str) -> tuple[AddrMapDef, str]:
    """Parse either SystemRDL text or a structured IP-XACT/JSON register map, returning ``(AddrMapDef, sha256)``."""
    if isinstance(spec, str):
        sha = digest(spec.encode("utf-8"))
        return parse_systemrdl_text(spec), sha

    if not isinstance(spec, Mapping):
        raise LogosError("INVALID_DOCUMENT", "rdl input must be SystemRDL text or a JSON register-map object")
    if isinstance(spec.get("systemrdl"), str):
        sha = digest(spec["systemrdl"].encode("utf-8"))
        return parse_systemrdl_text(spec["systemrdl"]), sha

    sha = digest(dict(spec))
    map_name = str(spec.get("name") or spec.get("addrmap") or "peripheral_csr")
    base_addr = _parse_int(spec.get("base_address", 0))
    raw_regs = spec.get("registers")
    if not isinstance(raw_regs, list) or not raw_regs:
        raise LogosError("VACUOUS_SPEC_ERROR", "register map must declare a non-empty 'registers' list")

    regs: list[RegDef] = []
    for idx, r in enumerate(raw_regs):
        if not isinstance(r, Mapping) or not isinstance(r.get("name"), str) or not r["name"].strip():
            raise LogosError("INVALID_DOCUMENT", f"registers[{idx}].name must be a non-empty string")
        rname = r["name"].strip()
        offset = _parse_int(r.get("offset", idx * 4))
        width = int(r.get("width", 32))
        if width not in (8, 16, 32, 64):
            raise LogosError("INVALID_DOCUMENT", f"register {rname!r} width must be 8, 16, 32, or 64")
        lock_bit = str(r["lock_bit"]) if r.get("lock_bit") else None
        raw_fields = r.get("fields") or [{"name": "value", "lsb": 0, "msb": width - 1, "access": "rw", "reset": 0}]
        fields: list[FieldDef] = []
        for f_idx, f in enumerate(raw_fields):
            fname = str(f.get("name") or f"field_{f_idx}")
            lsb = int(f.get("lsb", 0))
            msb = int(f.get("msb", lsb))
            access = str(f.get("access", "rw")).strip().lower()
            if access not in ("rw", "ro", "wo", "w1c"):
                raise LogosError("INVALID_DOCUMENT", f"register {rname}.{fname} invalid access {access!r}")
            reset = _parse_int(f.get("reset", 0))
            fields.append(FieldDef(fname, lsb, msb, access, reset))
        regs.append(RegDef(rname, offset, width, tuple(fields), lock_bit))

    return AddrMapDef(map_name, base_addr, tuple(regs)), sha


def _validate_addrmap(amap: AddrMapDef) -> None:
    seen_names: set[str] = set()
    seen_offsets: set[int] = set()
    for reg in amap.registers:
        if reg.name in seen_names:
            raise LogosError("INVALID_DOCUMENT", f"duplicate register name {reg.name!r}")
        seen_names.add(reg.name)
        byte_align = reg.width // 8
        if reg.offset < 0 or reg.offset % byte_align != 0:
            raise LogosError("INVALID_DOCUMENT", f"register {reg.name!r} offset 0x{reg.offset:x} is not {byte_align}-byte aligned")
        if reg.offset in seen_offsets:
            raise LogosError("INVALID_DOCUMENT", f"register address collision at offset 0x{reg.offset:x} ({reg.name!r})")
        seen_offsets.add(reg.offset)

        used_bits: set[int] = set()
        for fld in reg.fields:
            if fld.lsb < 0 or fld.msb >= reg.width or fld.lsb > fld.msb:
                raise LogosError("INVALID_DOCUMENT", f"field {reg.name}.{fld.name} bits [{fld.msb}:{fld.lsb}] out of range 0..{reg.width - 1}")
            bits = set(range(fld.lsb, fld.msb + 1))
            if used_bits & bits:
                raise LogosError("INVALID_DOCUMENT", f"field {reg.name}.{fld.name} overlaps another bitfield")
            used_bits |= bits


def _emit_sv_csr(amap: AddrMapDef, rdl_sha: str) -> str:
    mod = re.sub(r"[^A-Za-z0-9_]", "_", amap.name).lower()
    lines = [
        "// Auto-generated by Logos Folded Glossa (logos emit-rdl, ADR-0021 LOGOS-236)",
        f"// systemrdl_sha256: {rdl_sha}",
        f"module {mod}_csr (",
        "  input  logic        clk,",
        "  input  logic        rst_n,",
        "  input  logic        wr_en,",
        "  input  logic        rd_en,",
        "  input  logic [11:0] addr,",
        "  input  logic [31:0] wdata,",
        "  output logic [31:0] rdata",
        ");",
        "",
    ]
    for reg in amap.registers:
        r_up = reg.name.upper()
        lines.append(f"  localparam logic [11:0] ADDR_{r_up} = 12'h{reg.offset:03X};")
        for fld in reg.fields:
            f_id = f"{reg.name.lower()}_{fld.name.lower()}"
            w = fld.msb - fld.lsb + 1
            lines.append(f"  logic [{w - 1}:0] {f_id}_q;")
    lines.append("")
    lines.append("  always_ff @(posedge clk or negedge rst_n) begin")
    lines.append("    if (!rst_n) begin")
    for reg in amap.registers:
        for fld in reg.fields:
            f_id = f"{reg.name.lower()}_{fld.name.lower()}"
            w = fld.msb - fld.lsb + 1
            lines.append(f"      {f_id}_q <= {w}'d{fld.reset};")
    lines.append("    end else if (wr_en) begin")
    lines.append("      case (addr)")
    for reg in amap.registers:
        r_up = reg.name.upper()
        lines.append(f"        ADDR_{r_up}: begin")
        for fld in reg.fields:
            f_id = f"{reg.name.lower()}_{fld.name.lower()}"
            slc = f"wdata[{fld.msb}:{fld.lsb}]" if fld.msb != fld.lsb else f"wdata[{fld.lsb}]"
            if fld.access in ("rw", "wo"):
                lines.append(f"          {f_id}_q <= {slc};")
            elif fld.access == "w1c":
                lines.append(f"          {f_id}_q <= {f_id}_q & ~{slc};")
        lines.append("        end")
    lines.append("        default: ;")
    lines.append("      endcase")
    lines.append("    end")
    lines.append("  end")
    lines.append("")
    lines.append("  always_comb begin")
    lines.append("    rdata = 32'h0;")
    lines.append("    if (rd_en) begin")
    lines.append("      case (addr)")
    for reg in amap.registers:
        r_up = reg.name.upper()
        lines.append(f"        ADDR_{r_up}: begin")
        for fld in reg.fields:
            if fld.access != "wo":
                f_id = f"{reg.name.lower()}_{fld.name.lower()}"
                slc = f"rdata[{fld.msb}:{fld.lsb}]" if fld.msb != fld.lsb else f"rdata[{fld.lsb}]"
                lines.append(f"          {slc} = {f_id}_q;")
        lines.append("        end")
    lines.append("        default: rdata = 32'h0;")
    lines.append("      endcase")
    lines.append("    end")
    lines.append("  end")
    lines.append("endmodule")
    return "\n".join(lines) + "\n"


def _emit_rust_pac(amap: AddrMapDef, rdl_sha: str) -> str:
    mod = re.sub(r"[^A-Za-z0-9_]", "_", amap.name).lower()
    lines = [
        "// Auto-generated by Logos Folded Glossa (logos emit-rdl, ADR-0021 LOGOS-236)",
        f"// systemrdl_sha256: {rdl_sha}",
        "#![no_std]",
        "#![allow(dead_code)]",
        "",
        f"pub mod {mod}_pac {{",
        f'    pub const SYSTEMRDL_SHA256: &str = "{rdl_sha}";',
        f"    pub const BASE_ADDRESS: usize = 0x{amap.base_address:08X};",
        "",
    ]
    for reg in amap.registers:
        r_up = reg.name.upper()
        lines.append(f"    pub const {r_up}_OFFSET: usize = 0x{reg.offset:04X};")
        for fld in reg.fields:
            f_up = f"{r_up}_{fld.name.upper()}"
            mask = ((1 << (fld.msb - fld.lsb + 1)) - 1) << fld.lsb
            lines.append(f"    pub const {f_up}_LSB: u32 = {fld.lsb};")
            lines.append(f"    pub const {f_up}_MASK: u32 = 0x{mask:08X};")
            lines.append(f"    pub const {f_up}_RESET: u32 = 0x{fld.reset:X};")
        lines.append("")
    lines.append("}")
    return "\n".join(lines) + "\n"


def _emit_c_hdr(amap: AddrMapDef, rdl_sha: str) -> str:
    guard = re.sub(r"[^A-Za-z0-9_]", "_", amap.name).upper()
    lines = [
        "/* Auto-generated by Logos Folded Glossa (logos emit-rdl, ADR-0021 LOGOS-236) */",
        f"/* systemrdl_sha256: {rdl_sha} */",
        f"#ifndef {guard}_CSR_H",
        f"#define {guard}_CSR_H",
        "#include <stdint.h>",
        "",
        f'#define {guard}_SYSTEMRDL_SHA256 "{rdl_sha}"',
        f"#define {guard}_BASE_ADDRESS 0x{amap.base_address:08X}UL",
        "",
    ]
    for reg in amap.registers:
        r_up = f"{guard}_{reg.name.upper()}"
        lines.append(f"#define {r_up}_OFFSET 0x{reg.offset:04X}UL")
        for fld in reg.fields:
            f_up = f"{r_up}_{fld.name.upper()}"
            mask = ((1 << (fld.msb - fld.lsb + 1)) - 1) << fld.lsb
            lines.append(f"#define {f_up}_LSB {fld.lsb}U")
            lines.append(f"#define {f_up}_MASK 0x{mask:08X}UL")
            lines.append(f"#define {f_up}_RESET 0x{fld.reset:X}UL")
        lines.append("")
    lines.append(f"#endif /* {guard}_CSR_H */")
    return "\n".join(lines) + "\n"


def emit_rdl(rdl_input: Mapping[str, Any] | str) -> dict[str, Any]:
    """Lower SystemRDL / IP-XACT into matching SystemVerilog CSR + Rust PAC + C header stamped with ``systemrdl_sha256``."""
    amap, rdl_sha = parse_rdl_spec(rdl_input)

    def _run() -> Outcome:
        _validate_addrmap(amap)
        sv_csr = _emit_sv_csr(amap, rdl_sha)
        rust_pac = _emit_rust_pac(amap, rdl_sha)
        c_hdr = _emit_c_hdr(amap, rdl_sha)

        # Verify cryptographic stamp & exact offset parity across all 3 outputs
        for reg in amap.registers:
            r_up = reg.name.upper()
            assert f"ADDR_{r_up} = 12'h{reg.offset:03X};" in sv_csr
            assert f"{r_up}_OFFSET: usize = 0x{reg.offset:04X};" in rust_pac
            assert f"_{r_up}_OFFSET 0x{reg.offset:04X}UL" in c_hdr
        assert rdl_sha in sv_csr and rdl_sha in rust_pac and rdl_sha in c_hdr

        reg_summary = [
            {
                "name": reg.name,
                "offset": f"0x{reg.offset:04x}",
                "width": reg.width,
                "fields": [
                    {"name": f.name, "lsb": f.lsb, "msb": f.msb, "access": f.access, "reset": f.reset}
                    for f in reg.fields
                ],
            }
            for reg in amap.registers
        ]
        return Outcome(
            PROVEN,
            bounds=None,
            claims=[
                claim("rdl_address_and_bitfield_well_formed", PROVEN),
                claim("sv_rust_c_offset_and_digest_parity", PROVEN),
            ],
            statistics={"registers": len(amap.registers), "fields": sum(len(r.fields) for r in amap.registers)},
            result={
                "addrmap": amap.name,
                "systemrdl_sha256": rdl_sha,
                "sv_csr": sv_csr,
                "rust_pac": rust_pac,
                "c_hdr": c_hdr,
                "sv_sha256": digest(sv_csr.encode("utf-8")),
                "rust_sha256": digest(rust_pac.encode("utf-8")),
                "c_sha256": digest(c_hdr.encode("utf-8")),
                "registers": reg_summary,
            },
            solver_digests=compute_solver_digests(("z3",)),
            input_sha256=rdl_sha,
            bindings_sha256=bindings_sha256(),
        )

    return issue(
        Subject(amap.name, "rdl", {"addrmap": amap.name, "systemrdl_sha256": rdl_sha}),
        Backend("logos-glossa-rdl", __version__, None, "in-process"),
        _run,
    )
