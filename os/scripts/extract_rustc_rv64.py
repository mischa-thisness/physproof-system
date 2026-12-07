#!/usr/bin/env python3
"""Deterministic ELF64 / GNU ar RV64GC machine-code extractor and validator.

Pure Python stdlib (zero external tools required beyond `cargo`/`rustc` when
invoking live builds). Parses `liblean_os_rv64_bin.a` (or any ELF64 `.o`/`.elf`),
extracts exact 32-bit little-endian RV64GC instruction words for all exported
`rv64_*` symbols in `firmware/rv64-bin`, asserts:
  1. Valid ELF64 little-endian RISC-V (`EM_RISCV = 243`) object(s),
  2. Every `rv64_*` function has non-zero 4-byte-aligned size and 100%
     uncompressed 32-bit RV64GC instruction words (bits `[1:0] == 0b11`),
  3. ZERO relocations inside every extracted function body (pure register-only,
     position-independent, self-contained machine code),
  4. Every instruction decodes within `PhysProofISA.Stage3Isa.decodeStage3`'s verified
     RV64I + RV64M + RV64W + Zicsr subset.

Supports `--verify-against PhysProofOS/RustcValidation.lean` so CI can compile live
with `rustc --target riscv64gc-unknown-none-elf` and assert 100% byte-for-byte
parity against the formally verified machine words embedded in Lean 4.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import struct
import subprocess
import sys
from pathlib import Path
from typing import Dict, List, Optional, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_MANIFEST = REPO_ROOT / "firmware" / "rv64-bin" / "Cargo.toml"
DEFAULT_TARGET_DIR = REPO_ROOT / "firmware" / "target" / "rv64-bin"
DEFAULT_TARGET = "riscv64gc-unknown-none-elf"
DEFAULT_RUSTFLAGS = "-C target-feature=-c,-zca"

CORE_SYMBOLS: Tuple[str, ...] = (
    "rv64_encode_pmp_cfg",
    "rv64_encode_pmp_napot_4k",
    "rv64_is_wx_safe",
    "rv64_stage1_pmpcfg0",
    "rv64_stage1_pmpcfg0_is_wx_locked",
    "rv64_cap_allows",
    "rv64_syscall_required_cap",
    "rv64_syscall_authorized",
    "rv64_sv39_pte_is_valid_leaf",
    "rv64_sv39_pte_is_wx_safe",
)

CRYPTO_SYMBOLS: Tuple[str, ...] = (
    "rv64_vault_otp_seal_byte",
    "rv64_wc_mac_block",
)

EXPECTED_SYMBOLS: Tuple[str, ...] = CORE_SYMBOLS + CRYPTO_SYMBOLS

# Opcodes/instructions forbidden inside constant-time branchless crypto routines.
_BRANCH_MNEMONIC_PREFIXES = ("beq ", "bne ", "blt ", "bge ", "bltu ", "bgeu ")
_VARLAT_MNEMONIC_PREFIXES = ("divu ", "remu ")
_MEM_MNEMONIC_PREFIXES = ("lb ", "lh ", "lw ", "ld ", "lbu ", "lhu ", "lwu ", "sb ", "sh ", "sw ", "sd ")

# ELF64 constants
ELF_MAGIC = b"\x7fELF"
ELFCLASS64 = 2
ELFDATA2LSB = 1
EM_RISCV = 243

SHT_SYMTAB = 2
SHT_RELA = 4
SHT_REL = 9

STT_FUNC = 2
SHN_UNDEF = 0
SHN_LORESERVE = 0xFF00

AR_MAGIC = b"!<arch>\n"


def _read_cstr(blob: bytes, offset: int) -> str:
    if offset < 0 or offset >= len(blob):
        return ""
    end = blob.find(b"\x00", offset)
    if end == -1:
        end = len(blob)
    return blob[offset:end].decode("utf-8", errors="replace")


def parse_ar_members(data: bytes) -> List[Tuple[str, bytes]]:
    """Parse a GNU/SysV/BSD `.a` archive using pure stdlib."""
    if not data.startswith(AR_MAGIC):
        raise ValueError("Not a valid ar archive (missing !<arch>\\n header)")
    pos = len(AR_MAGIC)
    gnu_longnames = b""
    members: List[Tuple[str, bytes]] = []
    n = len(data)
    while pos + 60 <= n:
        hdr = data[pos : pos + 60]
        if hdr[58:60] != b"`\n":
            raise ValueError(f"Corrupt ar member header at byte offset {pos}")
        raw_name = hdr[0:16].decode("ascii", errors="replace")
        size_str = hdr[48:58].decode("ascii", errors="replace").strip()
        size = int(size_str)
        body_start = pos + 60
        body_end = body_start + size
        if body_end > n:
            raise ValueError(f"Truncated ar member {raw_name!r} at offset {pos}")
        body = data[body_start:body_end]
        pos = body_end + (size & 1)  # 2-byte alignment padding

        stripped = raw_name.strip()
        if stripped in ("/", "/SYM64/"):
            # Archive symbol index table — skip
            continue
        if stripped == "//":
            gnu_longnames = body
            continue
        if stripped.startswith("#1/"):
            # BSD extended filename prefix stored at start of body
            name_len = int(stripped[3:])
            name = body[:name_len].rstrip(b"\x00").decode("utf-8", errors="replace")
            body = body[name_len:]
        elif stripped.startswith("/") and stripped[1:].isdigit():
            # GNU SysV extended filename offset into `//` table
            off = int(stripped[1:])
            end = gnu_longnames.find(b"/\n", off)
            if end == -1:
                end = gnu_longnames.find(b"\n", off)
            if end == -1:
                end = len(gnu_longnames)
            name = gnu_longnames[off:end].decode("utf-8", errors="replace").rstrip("/")
        else:
            name = stripped.rstrip("/")
        members.append((name, body))
    return members


def decode_stage3_mnemonic(word: int) -> Tuple[bool, str]:
    """Check whether a 32-bit word is supported by `PhysProofISA.Stage3Isa.decodeStage3`."""
    if (word & 0x3) != 0x3:
        return False, f"COMPRESSED_OR_INVALID(0x{word:08x})"
    opcode = word & 0x7F
    rd = (word >> 7) & 0x1F
    funct3 = (word >> 12) & 0x7
    rs1 = (word >> 15) & 0x1F
    rs2 = (word >> 20) & 0x1F
    funct7 = (word >> 25) & 0x7F
    sh_hi = (word >> 26) & 0x3F
    shamt6 = (word >> 20) & 0x3F
    shamt5 = (word >> 20) & 0x1F
    imm12 = (word >> 20) & 0xFFF
    simm12 = imm12 - 0x1000 if (imm12 & 0x800) else imm12

    regs = [
        "zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2",
        "s0", "s1", "a0", "a1", "a2", "a3", "a4", "a5",
        "a6", "a7", "s2", "s3", "s4", "s5", "s6", "s7",
        "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6",
    ]
    r = lambda i: regs[i]

    if opcode == 0b0110111:
        return True, f"lui {r(rd)}, 0x{(word >> 12) & 0xFFFFF:x}"
    if opcode == 0b0010111:
        return True, f"auipc {r(rd)}, 0x{(word >> 12) & 0xFFFFF:x}"
    if opcode == 0b1101111:
        return True, f"jal {r(rd)}, ..."
    if opcode == 0b1100111 and funct3 == 0:
        if rd == 0 and rs1 == 1 and simm12 == 0:
            return True, "ret"
        return True, f"jalr {r(rd)}, {simm12}({r(rs1)})"
    if opcode == 0b1100011:
        bnames = {0: "beq", 1: "bne", 4: "blt", 5: "bge", 6: "bltu", 7: "bgeu"}
        if funct3 in bnames:
            b12 = (word >> 31) & 1
            b11 = (word >> 7) & 1
            b10_5 = (word >> 25) & 0x3F
            b4_1 = (word >> 8) & 0xF
            off = (b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1)
            if b12:
                off -= 1 << 13
            return True, f"{bnames[funct3]} {r(rs1)}, {r(rs2)}, {off:+d}"
    if opcode == 0b0000011:
        lnames = {0: "lb", 1: "lh", 2: "lw", 3: "ld", 4: "lbu", 5: "lhu", 6: "lwu"}
        if funct3 in lnames:
            return True, f"{lnames[funct3]} {r(rd)}, {simm12}({r(rs1)})"
    if opcode == 0b0100011:
        snames = {0: "sb", 1: "sh", 2: "sw", 3: "sd"}
        if funct3 in snames:
            return True, f"{snames[funct3]} {r(rs2)}, imm({r(rs1)})"
    if opcode == 0b0010011:
        inames = {0: "addi", 2: "slti", 3: "sltiu", 4: "xori", 6: "ori", 7: "andi"}
        if funct3 in inames:
            return True, f"{inames[funct3]} {r(rd)}, {r(rs1)}, {simm12}"
        if funct3 == 1 and sh_hi == 0:
            return True, f"slli {r(rd)}, {r(rs1)}, {shamt6}"
        if funct3 == 5 and sh_hi == 0:
            return True, f"srli {r(rd)}, {r(rs1)}, {shamt6}"
        if funct3 == 5 and sh_hi == 0b010000:
            return True, f"srai {r(rd)}, {r(rs1)}, {shamt6}"
    if opcode == 0b0110011:
        if funct7 == 0b0000000:
            onames = {0: "add", 1: "sll", 2: "slt", 3: "sltu", 4: "xor", 5: "srl", 6: "or", 7: "and"}
            if funct3 in onames:
                return True, f"{onames[funct3]} {r(rd)}, {r(rs1)}, {r(rs2)}"
        elif funct7 == 0b0100000:
            if funct3 == 0:
                return True, f"sub {r(rd)}, {r(rs1)}, {r(rs2)}"
            if funct3 == 5:
                return True, f"sra {r(rd)}, {r(rs1)}, {r(rs2)}"
        elif funct7 == 0b0000001:
            mnames = {0: "mul", 3: "mulhu", 5: "divu", 7: "remu"}
            if funct3 in mnames:
                return True, f"{mnames[funct3]} {r(rd)}, {r(rs1)}, {r(rs2)}"
    if opcode == 0b0011011:
        if funct3 == 0:
            return True, f"addiw {r(rd)}, {r(rs1)}, {simm12}"
        if funct3 == 1 and funct7 == 0:
            return True, f"slliw {r(rd)}, {r(rs1)}, {shamt5}"
        if funct3 == 5 and funct7 == 0:
            return True, f"srliw {r(rd)}, {r(rs1)}, {shamt5}"
        if funct3 == 5 and funct7 == 0b0100000:
            return True, f"sraiw {r(rd)}, {r(rs1)}, {shamt5}"
    if opcode == 0b0111011:
        if funct7 == 0b0000000:
            wnames = {0: "addw", 1: "sllw", 5: "srlw"}
            if funct3 in wnames:
                return True, f"{wnames[funct3]} {r(rd)}, {r(rs1)}, {r(rs2)}"
        elif funct7 == 0b0100000:
            if funct3 == 0:
                return True, f"subw {r(rd)}, {r(rs1)}, {r(rs2)}"
            if funct3 == 5:
                return True, f"sraw {r(rd)}, {r(rs1)}, {r(rs2)}"
    if opcode == 0b0001111:
        return True, "fence"
    if opcode == 0b1110011:
        if word == 0x00000073:
            return True, "ecall"
        if word == 0x10500073:
            return True, "wfi"
        if word == 0x30200073:
            return True, "mret"
        if funct3 == 0 and funct7 == 0b0001001 and rd == 0:
            return True, f"sfence.vma {r(rs1)}, {r(rs2)}"
        cnames = {1: "csrrw", 2: "csrrs", 3: "csrrc", 5: "csrrwi", 6: "csrrsi", 7: "csrrci"}
        if funct3 in cnames:
            return True, f"{cnames[funct3]} {r(rd)}, ..."
    return False, f"UNSUPPORTED(0x{word:08x}, op=0x{opcode:02x}, f3={funct3}, f7=0x{funct7:02x})"


def extract_elf64_rv64_symbols(
    elf_bytes: bytes,
    source_name: str,
    prefix: str = "rv64_",
) -> Dict[str, dict]:
    """Parse one ELF64 little-endian RISC-V object and extract matching functions."""
    if len(elf_bytes) < 64 or elf_bytes[:4] != ELF_MAGIC:
        return {}
    ei_class = elf_bytes[4]
    ei_data = elf_bytes[5]
    if ei_class != ELFCLASS64 or ei_data != ELFDATA2LSB:
        raise ValueError(
            f"{source_name}: expected ELF64 little-endian (class=2, data=1), "
            f"got class={ei_class}, data={ei_data}"
        )
    (
        _e_type,
        e_machine,
        _e_version,
        _e_entry,
        _e_phoff,
        e_shoff,
        _e_flags,
        _e_ehsize,
        _e_phentsize,
        _e_phnum,
        e_shentsize,
        e_shnum,
        e_shstrndx,
    ) = struct.unpack_from("<HHIQQQIHHHHHH", elf_bytes, 16)
    if e_machine != EM_RISCV:
        raise ValueError(f"{source_name}: expected EM_RISCV ({EM_RISCV}), got {e_machine}")

    # Parse all section headers (Elf64_Shdr: 64 bytes)
    sections = []
    for idx in range(e_shnum):
        off = e_shoff + idx * e_shentsize
        sh = struct.unpack_from("<IIQQQQIIQQ", elf_bytes, off)
        sections.append(
            {
                "index": idx,
                "sh_name": sh[0],
                "sh_type": sh[1],
                "sh_flags": sh[2],
                "sh_addr": sh[3],
                "sh_offset": sh[4],
                "sh_size": sh[5],
                "sh_link": sh[6],
                "sh_info": sh[7],
                "sh_addralign": sh[8],
                "sh_entsize": sh[9],
            }
        )

    shstrtab_sec = sections[e_shstrndx]
    shstrtab = elf_bytes[
        shstrtab_sec["sh_offset"] : shstrtab_sec["sh_offset"] + shstrtab_sec["sh_size"]
    ]
    for sec in sections:
        sec["name"] = _read_cstr(shstrtab, sec["sh_name"])

    # Index relocations per target section (sh_info -> list of (r_offset, r_type))
    relocs_by_sec: Dict[int, List[Tuple[int, int]]] = {}
    for sec in sections:
        if sec["sh_type"] in (SHT_RELA, SHT_REL):
            target_sec = sec["sh_info"]
            entsize = sec["sh_entsize"] or (24 if sec["sh_type"] == SHT_RELA else 16)
            count = sec["sh_size"] // entsize
            base = sec["sh_offset"]
            entries = relocs_by_sec.setdefault(target_sec, [])
            for i in range(count):
                r_offset, r_info = struct.unpack_from("<QQ", elf_bytes, base + i * entsize)
                r_type = r_info & 0xFFFFFFFF
                entries.append((r_offset, r_type))

    found: Dict[str, dict] = {}
    for sec in sections:
        if sec["sh_type"] != SHT_SYMTAB:
            continue
        strtab_sec = sections[sec["sh_link"]]
        strtab = elf_bytes[
            strtab_sec["sh_offset"] : strtab_sec["sh_offset"] + strtab_sec["sh_size"]
        ]
        entsize = sec["sh_entsize"] or 24
        count = sec["sh_size"] // entsize
        base = sec["sh_offset"]
        for i in range(count):
            st_name, st_info, _st_other, st_shndx, st_value, st_size = struct.unpack_from(
                "<IBBHQQ", elf_bytes, base + i * entsize
            )
            sym_type = st_info & 0xF
            if sym_type != STT_FUNC or st_shndx == SHN_UNDEF or st_shndx >= SHN_LORESERVE:
                continue
            name = _read_cstr(strtab, st_name)
            if not name.startswith(prefix):
                continue
            if st_size == 0:
                raise ValueError(f"{source_name}: symbol {name} has zero size")
            if st_size % 4 != 0:
                raise ValueError(
                    f"{source_name}: symbol {name} size {st_size} is not 4-byte aligned "
                    f"(compressed RVC instructions emitted? Ensure RUSTFLAGS='{DEFAULT_RUSTFLAGS}')"
                )
            text_sec = sections[st_shndx]
            # For relocatable `.o`, st_value is section-relative offset; for linked ELF, subtract sh_addr.
            sec_rel_off = st_value - text_sec["sh_addr"]
            if sec_rel_off < 0 or sec_rel_off + st_size > text_sec["sh_size"]:
                raise ValueError(
                    f"{source_name}: symbol {name} range [{sec_rel_off}, {sec_rel_off + st_size}) "
                    f"out of bounds for section {text_sec['name']} (size {text_sec['sh_size']})"
                )

            # Assert ZERO relocations inside [sec_rel_off, sec_rel_off + st_size)
            bad_relocs = [
                (r_off, r_type)
                for (r_off, r_type) in relocs_by_sec.get(st_shndx, [])
                if sec_rel_off <= r_off < sec_rel_off + st_size
            ]
            if bad_relocs:
                raise ValueError(
                    f"{source_name}: symbol {name} contains {len(bad_relocs)} relocation(s) "
                    f"(not self-contained): {bad_relocs}"
                )

            file_off = text_sec["sh_offset"] + sec_rel_off
            raw = elf_bytes[file_off : file_off + st_size]
            words = list(struct.unpack(f"<{st_size // 4}I", raw))
            disasm = []
            for idx_w, w in enumerate(words):
                ok, mnem = decode_stage3_mnemonic(w)
                if not ok:
                    raise ValueError(
                        f"{source_name}: symbol {name} word[{idx_w}] = 0x{w:08x} "
                        f"is not in Stage3Isa uncompressed RV64GC subset: {mnem}"
                    )
                disasm.append(mnem)

            if name in found:
                raise ValueError(f"Duplicate symbol {name} in {source_name}")
            found[name] = {
                "symbol": name,
                "source": source_name,
                "section": text_sec["name"],
                "byte_size": st_size,
                "word_count": len(words),
                "words": words,
                "disasm": disasm,
                "relocations": 0,
                "sha256": hashlib.sha256(raw).hexdigest(),
            }
    return found


def extract_from_path(input_path: Path, prefix: str = "rv64_") -> Dict[str, dict]:
    """Extract all `rv64_*` functions from an `.a` archive or `.o`/`.elf` file."""
    data = input_path.read_bytes()
    combined: Dict[str, dict] = {}
    if data.startswith(AR_MAGIC):
        for member_name, member_bytes in parse_ar_members(data):
            if member_bytes.startswith(ELF_MAGIC):
                syms = extract_elf64_rv64_symbols(member_bytes, member_name, prefix=prefix)
                for k, v in syms.items():
                    if k in combined:
                        raise ValueError(f"Duplicate symbol {k} across archive members")
                    combined[k] = v
    elif data.startswith(ELF_MAGIC):
        combined = extract_elf64_rv64_symbols(data, input_path.name, prefix=prefix)
    else:
        raise ValueError(f"Unrecognized binary format (expected .a archive or ELF64): {input_path}")
    return combined


def build_rv64_staticlib(
    manifest: Path,
    target_dir: Path,
    target: str = DEFAULT_TARGET,
    rustflags: str = DEFAULT_RUSTFLAGS,
) -> Path:
    """Compile `firmware/rv64-bin` for `riscv64gc-unknown-none-elf` and return `.a` path."""
    env = os.environ.copy()
    env["RUSTFLAGS"] = rustflags
    cmd = [
        "cargo",
        "build",
        "--manifest-path",
        str(manifest),
        "--target-dir",
        str(target_dir),
        "--release",
        "--target",
        target,
    ]
    res = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if res.returncode != 0:
        sys.stderr.write(res.stdout)
        sys.stderr.write(res.stderr)
        raise RuntimeError(f"cargo build failed (exit {res.returncode}): {' '.join(cmd)}")
    archive = target_dir / target / "release" / "liblean_os_rv64_bin.a"
    if not archive.is_file():
        raise FileNotFoundError(f"Expected staticlib archive not found: {archive}")
    return archive


def parse_lean_word_lists(lean_path: Path) -> Dict[str, List[int]]:
    """Parse `def rv64_*_words : List (BitVec 32) := [ ... ]` (including body ++ [ret]) from Lean source."""
    text = lean_path.read_text(encoding="utf-8")
    # Strip `--` single-line comments before matching list literals
    cleaned_lines = []
    for line in text.splitlines():
        idx = line.find("--")
        cleaned_lines.append(line[:idx] if idx != -1 else line)
    cleaned = "\n".join(cleaned_lines)

    word_pat = re.compile(r"0x([0-9a-fA-F_]+)#32")
    raw_lists: Dict[str, List[int]] = {}
    list_pat = re.compile(
        r"def\s+(rv64_[a-zA-Z0-9_]+)\s*:\s*List\s*\(BitVec\s+32\)\s*:=\s*\[(.*?)\]",
        re.DOTALL,
    )
    for m in list_pat.finditer(cleaned):
        name = m.group(1)
        raw_lists[name] = [int(h.replace("_", ""), 16) for h in word_pat.findall(m.group(2))]

    parsed: Dict[str, List[int]] = {}
    for name, words in raw_lists.items():
        if name.endswith("_words"):
            parsed[name[: -len("_words")]] = words

    # Also support compositions like `def rv64_foo_words : List (BitVec 32) := rv64_foo_body ++ [0x00008067#32]`
    # or `def rv64_foo_words : List (BitVec 32) := rv64_foo_blk1 ++ rv64_foo_blk2 ++ [0x00008067#32]`.
    comp_pat = re.compile(
        r"def\s+(rv64_[a-zA-Z0-9_]+)_words\s*:\s*List\s*\(BitVec\s+32\)\s*:=\s*([^\n]+)"
    )
    for m in comp_pat.finditer(cleaned):
        sym = m.group(1)
        if sym in parsed:
            continue
        expr = m.group(2).strip()
        if "++" not in expr:
            continue
        combined: List[int] = []
        ok = True
        for part in expr.split("++"):
            part = part.strip()
            if part.startswith("[") and part.endswith("]"):
                combined.extend(int(h.replace("_", ""), 16) for h in word_pat.findall(part))
            elif part in raw_lists:
                combined.extend(raw_lists[part])
            else:
                ok = False
                break
        if ok and combined:
            parsed[sym] = combined

    return parsed


def verify_crypto_ct_structure(extracted: Dict[str, dict], symbols: Tuple[str, ...]) -> List[str]:
    """Assert branchless, zero-division, zero-memory-op structure for constant-time crypto routines."""
    errors: List[str] = []
    for sym in symbols:
        if sym not in CRYPTO_SYMBOLS or sym not in extracted:
            continue
        info = extracted[sym]
        if info["relocations"] != 0:
            errors.append(f"{sym}: expected 0 relocations, found {info['relocations']}")
        for idx, mnem in enumerate(info["disasm"]):
            if mnem.startswith(_BRANCH_MNEMONIC_PREFIXES):
                errors.append(f"{sym}[{idx}]: forbidden conditional branch `{mnem}` in constant-time crypto routine")
            if mnem.startswith(_VARLAT_MNEMONIC_PREFIXES):
                errors.append(f"{sym}[{idx}]: forbidden variable-latency op `{mnem}` in constant-time crypto routine")
            if mnem.startswith(_MEM_MNEMONIC_PREFIXES):
                errors.append(f"{sym}[{idx}]: forbidden memory op `{mnem}` in constant-time crypto routine")
    return errors


def format_lean_definitions(extracted: Dict[str, dict], symbols: Tuple[str, ...] = EXPECTED_SYMBOLS) -> str:
    """Emit Lean 4 `List (BitVec 32)` definitions for all extracted functions."""
    lines: List[str] = []
    for sym in symbols:
        if sym not in extracted:
            continue
        info = extracted[sym]
        lines.append(
            f"/-- Live `rustc --target riscv64gc-unknown-none-elf` machine code for `{sym}` "
            f"({info['word_count']} insns, {info['byte_size']} bytes, 0 relocations). -/"
        )
        lines.append(f"def {sym}_words : List (BitVec 32) := [")
        for idx, (w, mnem) in enumerate(zip(info["words"], info["disasm"])):
            comma = "," if idx + 1 < len(info["words"]) else ""
            lines.append(f"  0x{w:08X}#32{comma:<2} -- +{idx * 4:02x}: {mnem}")
        lines.append("]")
        lines.append("")
    return "\n".join(lines)


def get_rustc_version() -> str:
    try:
        out = subprocess.check_output(["rustc", "--version"], text=True).strip()
        return out
    except Exception:
        return "unknown"


def main(argv: Optional[List[str]] = None) -> int:
    ap = argparse.ArgumentParser(
        description="Extract and verify live rustc RV64GC machine words for PhysProofOS."
    )
    ap.add_argument(
        "--input",
        type=Path,
        default=None,
        help="Path to an existing .a archive or ELF64 .o/.elf file (skips cargo build).",
    )
    ap.add_argument(
        "--manifest",
        type=Path,
        default=DEFAULT_MANIFEST,
        help=f"Cargo.toml manifest for rv64-bin (default: {DEFAULT_MANIFEST}).",
    )
    ap.add_argument(
        "--target-dir",
        type=Path,
        default=DEFAULT_TARGET_DIR,
        help=f"Cargo target directory (default: {DEFAULT_TARGET_DIR}).",
    )
    ap.add_argument(
        "--rustflags",
        type=str,
        default=DEFAULT_RUSTFLAGS,
        help=f"RUSTFLAGS for live compilation (default: {DEFAULT_RUSTFLAGS!r}).",
    )
    ap.add_argument(
        "--no-build",
        action="store_true",
        help="Do not run cargo build; read pre-built archive from --target-dir.",
    )
    ap.add_argument(
        "--verify-against",
        type=Path,
        action="append",
        default=None,
        help="Verify 100%% word-for-word parity against `def rv64_*_words` in one or more Lean files.",
    )
    ap.add_argument(
        "--symbol-set",
        choices=("auto", "core", "crypto", "all"),
        default="auto",
        help="Which symbol set to verify/report (default: auto-detect from --verify-against, else all).",
    )
    ap.add_argument(
        "--emit-lean",
        action="store_true",
        help="Print Lean 4 `List (BitVec 32)` definitions to stdout.",
    )
    ap.add_argument(
        "--json",
        action="store_true",
        help="Print structured JSON extraction report to stdout.",
    )
    args = ap.parse_args(argv)

    if args.symbol_set == "core":
        target_symbols = CORE_SYMBOLS
    elif args.symbol_set == "crypto":
        target_symbols = CRYPTO_SYMBOLS
    elif args.symbol_set == "all":
        target_symbols = EXPECTED_SYMBOLS
    else:
        if args.verify_against and len(args.verify_against) == 1:
            fname = args.verify_against[0].name
            if fname == "RustcValidation.lean":
                target_symbols = CORE_SYMBOLS
            elif fname == "RustcCryptoValidation.lean":
                target_symbols = CRYPTO_SYMBOLS
            else:
                target_symbols = EXPECTED_SYMBOLS
        else:
            target_symbols = EXPECTED_SYMBOLS

    if args.input is not None:
        bin_path = args.input
    elif args.no_build:
        bin_path = args.target_dir / DEFAULT_TARGET / "release" / "liblean_os_rv64_bin.a"
    else:
        bin_path = build_rv64_staticlib(
            manifest=args.manifest,
            target_dir=args.target_dir,
            rustflags=args.rustflags,
        )

    extracted = extract_from_path(bin_path)
    missing = [s for s in target_symbols if s not in extracted]
    if missing:
        sys.stderr.write(f"ERROR: Missing expected rv64_* symbol(s) in {bin_path}: {missing}\n")
        return 1

    ct_errors = verify_crypto_ct_structure(extracted, target_symbols)
    if ct_errors:
        for err in ct_errors:
            sys.stderr.write(f"CT_STRUCTURE_ERROR: {err}\n")
        return 1

    if args.verify_against:
        lean_words: Dict[str, List[int]] = {}
        for lean_path in args.verify_against:
            file_words = parse_lean_word_lists(lean_path)
            if not file_words:
                sys.stderr.write(
                    f"ERROR: No `def rv64_*_words : List (BitVec 32)` definitions found in {lean_path}\n"
                )
                return 1
            for k, v in file_words.items():
                if k in lean_words:
                    sys.stderr.write(f"ERROR: Duplicate `{k}_words` across --verify-against files\n")
                    return 1
                lean_words[k] = v

        mismatches = 0
        verified = 0
        for sym in target_symbols:
            if sym not in lean_words:
                sys.stderr.write(f"ERROR: Missing `{sym}_words` in {args.verify_against}\n")
                mismatches += 1
                continue
            live = extracted[sym]["words"]
            expected = lean_words[sym]
            if live != expected:
                sys.stderr.write(f"MISMATCH in {sym}:\n")
                sys.stderr.write(f"  live ({len(live)} words):     {[f'0x{w:08X}' for w in live]}\n")
                sys.stderr.write(f"  lean ({len(expected)} words): {[f'0x{w:08X}' for w in expected]}\n")
                mismatches += 1
            else:
                verified += 1
        if mismatches > 0:
            sys.stderr.write(
                f"FAILED: {mismatches} symbol mismatch(es) between live rustc and {args.verify_against}\n"
            )
            return 1
        total_insns = sum(extracted[s]["word_count"] for s in target_symbols)
        total_bytes = sum(extracted[s]["byte_size"] for s in target_symbols)
        targets_str = ", ".join(str(p) for p in args.verify_against)
        print(
            f"VERIFIED: {verified}/{len(target_symbols)} rustc RV64GC functions "
            f"({total_insns} insns, {total_bytes} bytes, 0 relocations) match "
            f"{targets_str} byte-for-byte [{get_rustc_version()}]."
        )
        return 0

    if args.emit_lean:
        print(format_lean_definitions(extracted, target_symbols))
        return 0

    if args.json:
        payload = {
            "rustc_version": get_rustc_version(),
            "target": DEFAULT_TARGET,
            "rustflags": args.rustflags,
            "binary": str(bin_path),
            "function_count": len(target_symbols),
            "total_instructions": sum(extracted[s]["word_count"] for s in target_symbols),
            "total_bytes": sum(extracted[s]["byte_size"] for s in target_symbols),
            "functions": {
                s: {
                    **extracted[s],
                    "words_hex": [f"0x{w:08X}" for w in extracted[s]["words"]],
                }
                for s in target_symbols
            },
        }
        print(json.dumps(payload, indent=2))
        return 0

    total_insns = sum(extracted[s]["word_count"] for s in target_symbols)
    total_bytes = sum(extracted[s]["byte_size"] for s in target_symbols)
    print(f"rustc: {get_rustc_version()} | target: {DEFAULT_TARGET} | flags: {args.rustflags}")
    print(f"binary: {bin_path}")
    print(f"extracted: {len(target_symbols)} functions, {total_insns} insns, {total_bytes} bytes, 0 relocations\n")
    for sym in target_symbols:
        info = extracted[sym]
        print(f"  {sym} ({info['word_count']} insns, {info['byte_size']} B, sha256={info['sha256'][:12]}):")
        for idx, (w, mnem) in enumerate(zip(info["words"], info["disasm"])):
            print(f"    +{idx * 4:02x}: 0x{w:08X}   {mnem}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
