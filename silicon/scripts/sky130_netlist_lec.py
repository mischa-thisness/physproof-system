#!/usr/bin/env python3
"""
PhysProof-SoC — Post-PnR SKY130A Gate-Level Netlist vs RTL Formal Equivalence (Roadmap §7.4).

Uses Yosys to establish three complementary equivalence checks between the Lean-emitted RTL
(`silicon/rtl/physproof_soc.v`) and the placed-and-routed SKY130A gate-level netlist
(`runs/sky130_guard/final/nl/<design>.nl.v`) linked with the official SkyWater
`sky130_fd_sc_hd` Liberty cell definitions (`read_liberty`):

  1. Inductive equivalence (`equiv_make` + `async2sync` + `equiv_struct` +
     `equiv_simple -undef` + `equiv_induct -undef -seq 4` + `equiv_status -assert`),
     recording `equiv_simple_proven` and `equiv_induct_additional` separately.
  2. Exact base-case equivalence on all `$equiv` cells (`equiv_miter -assert -undef` +
     `sat -seq 6 -enable_undef -set-def-inputs -set-at 1 rst_n 0 -prove-asserts -verify`),
     proving every unproven `$equiv` cell (every internal register and output cutpoint)
     from reset across 6 cycles (cycle 1 `rst_n = 0`, cycles 2..6 free defined inputs),
     strictly covering `equiv_induct`'s 4-cycle base window.
  3. Bounded primary-output equivalence from reset (`miter -equiv -flatten -make_assert
     -make_outputs` + `sat -seq 10 -enable_undef -set-def-inputs -set-at 1 in_rst_n 0
     -prove trigger 0 -verify`), proving bit-exact primary-output agreement (`uo_out`,
     `uio_out`, `uio_oe`) across 10 cycles from reset (cycle 1 reset, cycle 2 start,
     cycles 3..7 steps 1..5, cycles 8..10 post-completion `done`/`mac_ok`/tag observation).

Fail-closed guarantees:
  - Missing RTL, netlist, Liberty file, or `yosys` binary exits non-zero.
  - Every non-physical cell instantiated in the post-PnR netlist must be defined in the
    Liberty file; only verified zero-output physical-only cells (`tap*`, `fill*`, `decap*`,
    `diode*`, `endcap*`, `probec*`) may be stubbed/stripped.
  - Passing requires ALL THREE Yosys proofs to succeed (`rc == 0`, `equiv_cells_proven > 0`,
    `equiv_cells_unproven == 0`, `base_case_assert_cells > 0`, and
    `SAT proof finished - no model found: SUCCESS!` on both base-case and output BMC).
  - With `--mutant-test`, runs a diverse negative-control suite across real post-PnR
    datapath (`pp_mac61_seq`, incl. `msg_reg[10]` reset-polarity flip), security-gate
    (`pp_vault_gate`, `pp_pmp_lock_byte`), and control cells against inductive LEC, plus
    dedicated reset-polarity mutants against BOTH the `equiv_miter` base-case check
    (`base_case_mutant_control == "killed"`) and the 10-cycle output BMC
    (`bmc_mutant_control == "killed"`).
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent

_SCRUB_PATTERNS = (
    (re.compile(r"[A-Za-z]:\\Users\\[^\\\s\"'`]+", re.IGNORECASE), "<home>"),
    (re.compile(r"/Users/[A-Za-z0-9._-]+"), "<home>"),
    (re.compile(r"/home/[A-Za-z0-9._-]+"), "<home>"),
)

_SENSITIVE_ENV_SUBSTRINGS = (
    "TOKEN",
    "SECRET",
    "KEY",
    "PASSWORD",
    "PASSWD",
    "AUTH",
    "CREDENTIAL",
    "COOKIE",
)

# Physical-only SKY130 standard cells that carry no logic output.
_PHYSICAL_ONLY_RE = re.compile(
    r"^sky130_fd_sc_hd__(?:tap\w*|fill\w*|decap\w*|diode\w*|endcap\w*|probec\w*|lpflow_decap\w*)$"
)
_CELL_INST_RE = re.compile(
    r"^\s*(sky130_fd_sc_hd__\w+)\s+(\S+)\s*\((.*?)\);\s*$",
    re.MULTILINE | re.DOTALL,
)
_PORT_CONN_RE = re.compile(r"\.(\w+)\s*\(")
_LIB_CELL_RE = re.compile(r'^\s*cell\s*\(\s*"?([A-Za-z0-9_]+)"?\s*\)\s*\{', re.MULTILINE)
_EQUIV_FOUND_RE = re.compile(r"Found\s+(\d+)\s+\$equiv\s+cells\s+in\s+equiv:")
_EQUIV_SUMMARY_RE = re.compile(
    r"Of\s+those\s+cells\s+(\d+)\s+are\s+proven\s+and\s+(\d+)\s+are\s+unproven\."
)
_EQUIV_UNPROVEN_ERR_RE = re.compile(r"Found\s+(?:a\s+total\s+of\s+)?(\d+)\s+unproven\s+\$equiv\s+cells")
_STAT_ASSERT_RE = re.compile(r"^\s*(?:(\d+)\s+\$assert|\$assert\s+(\d+))\s*$", re.MULTILINE)

# Pin-compatible combinational gate swaps (identical pin names and arity).
_PIN_COMPATIBLE_SWAPS: tuple[tuple[str, str], ...] = (
    ("sky130_fd_sc_hd__and2_2", "sky130_fd_sc_hd__or2_2"),
    ("sky130_fd_sc_hd__or2_2", "sky130_fd_sc_hd__and2_2"),
    ("sky130_fd_sc_hd__nand2_2", "sky130_fd_sc_hd__nor2_2"),
    ("sky130_fd_sc_hd__nor2_2", "sky130_fd_sc_hd__nand2_2"),
    ("sky130_fd_sc_hd__and3_2", "sky130_fd_sc_hd__or3_2"),
    ("sky130_fd_sc_hd__or3_2", "sky130_fd_sc_hd__and3_2"),
    ("sky130_fd_sc_hd__nand3_2", "sky130_fd_sc_hd__nor3_2"),
    ("sky130_fd_sc_hd__nor3_2", "sky130_fd_sc_hd__nand3_2"),
    ("sky130_fd_sc_hd__and4_2", "sky130_fd_sc_hd__or4_2"),
    ("sky130_fd_sc_hd__or4_2", "sky130_fd_sc_hd__and4_2"),
    ("sky130_fd_sc_hd__nand4_2", "sky130_fd_sc_hd__nor4_2"),
    ("sky130_fd_sc_hd__nor4_2", "sky130_fd_sc_hd__nand4_2"),
    ("sky130_fd_sc_hd__and2_1", "sky130_fd_sc_hd__or2_1"),
    ("sky130_fd_sc_hd__and2_4", "sky130_fd_sc_hd__or2_4"),
    ("sky130_fd_sc_hd__nand2_1", "sky130_fd_sc_hd__nor2_1"),
    ("sky130_fd_sc_hd__nand2_4", "sky130_fd_sc_hd__nor2_4"),
)


def scrub(text: str) -> str:
    out = text
    for pat, repl in _SCRUB_PATTERNS:
        out = pat.sub(repl, out)
    return out


def sanitized_subprocess_env(base_env: dict[str, str] | None = None) -> dict[str, str]:
    src = os.environ if base_env is None else base_env
    clean: dict[str, str] = {}
    for k, v in src.items():
        ku = k.upper()
        if ku.startswith("PHYSPROOF_") or any(tok in ku for tok in _SENSITIVE_ENV_SUBSTRINGS):
            continue
        clean[k] = v
    return clean


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def discover_liberty_path(run_dir: pathlib.Path, explicit_lib: str = "") -> pathlib.Path:
    """Resolve the SKY130A Liberty cell model file; raises SystemExit if absent."""
    if explicit_lib:
        p = pathlib.Path(explicit_lib)
        if not p.is_file():
            raise SystemExit(f"Liberty file not found: {p}")
        return p

    resolved_path = run_dir / "resolved.json"
    if resolved_path.is_file():
        try:
            cfg = json.loads(resolved_path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            raise SystemExit(f"Cannot read {resolved_path}: {exc}")
        if isinstance(cfg, dict):
            lib_map = cfg.get("LIB")
            if isinstance(lib_map, dict):
                for corner in ("nom_tt_025C_1v80", "max_tt_025C_1v80", "min_tt_025C_1v80"):
                    vals = lib_map.get(corner) or []
                    if isinstance(vals, str):
                        vals = [vals]
                    for v in vals:
                        vp = pathlib.Path(str(v))
                        if vp.is_file():
                            return vp
                for vals in lib_map.values():
                    if isinstance(vals, str):
                        vals = [vals]
                    if isinstance(vals, list):
                        for v in vals:
                            vp = pathlib.Path(str(v))
                            if vp.is_file():
                                return vp
            pdk_root = cfg.get("PDK_ROOT")
            if pdk_root:
                pdk = str(cfg.get("PDK") or "sky130A")
                scl = str(cfg.get("STD_CELL_LIBRARY") or "sky130_fd_sc_hd")
                cand = (
                    pathlib.Path(str(pdk_root))
                    / pdk
                    / "libs.ref"
                    / scl
                    / "lib"
                    / f"{scl}__tt_025C_1v80.lib"
                )
                if cand.is_file():
                    return cand

    search_roots: list[pathlib.Path] = []
    if os.environ.get("PDK_ROOT"):
        search_roots.append(pathlib.Path(os.environ["PDK_ROOT"]))
    search_roots.append(pathlib.Path.home() / ".ciel")
    for sr in search_roots:
        if not sr.is_dir():
            continue
        direct = sr / "sky130A" / "libs.ref" / "sky130_fd_sc_hd" / "lib" / "sky130_fd_sc_hd__tt_025C_1v80.lib"
        if direct.is_file():
            return direct
        for cand in sorted(sr.rglob("sky130_fd_sc_hd__tt_025C_1v80.lib")):
            if cand.is_file():
                return cand

    raise SystemExit(
        "SKY130A Liberty file (sky130_fd_sc_hd__tt_025C_1v80.lib) not found; pass --liberty or set PDK_ROOT"
    )


def parse_liberty_cell_names(liberty_path: pathlib.Path) -> set[str]:
    text = liberty_path.read_text(encoding="utf-8", errors="replace")
    return set(_LIB_CELL_RE.findall(text))


def inspect_netlist_cells(netlist_text: str) -> tuple[int, dict[str, set[str]]]:
    """Return (total_instances, {cell_type: set_of_connected_port_names}) from a structural netlist."""
    total = 0
    ports_by_type: dict[str, set[str]] = {}
    for m in _CELL_INST_RE.finditer(netlist_text):
        total += 1
        ctype = m.group(1)
        ports = set(_PORT_CONN_RE.findall(m.group(3)))
        ports_by_type.setdefault(ctype, set()).update(ports)
    return total, ports_by_type


def build_physical_stubs(
    ports_by_type: dict[str, set[str]],
    liberty_cells: set[str],
) -> tuple[str, list[str]]:
    """
    Validate all instantiated cells against `liberty_cells` and emit minimal empty Verilog
    stubs strictly for physical-only zero-output cells absent from the Liberty file.

    Raises RuntimeError (fail-closed) if any non-physical cell is missing from the Liberty
    file or if a physical-only cell connects to any unexpected port (anything other than
    zero ports or the input-only `DIODE` pin).
    """
    stubs: list[str] = []
    physical_present: list[str] = []
    missing_logic: list[str] = []

    for ctype in sorted(ports_by_type):
        ports = ports_by_type[ctype]
        if _PHYSICAL_ONLY_RE.match(ctype):
            disallowed = ports - {"DIODE"}
            if disallowed:
                raise RuntimeError(
                    f"Physical-only cell {ctype} has unexpected port(s): {sorted(disallowed)}"
                )
            physical_present.append(ctype)
            if ctype not in liberty_cells:
                if "DIODE" in ports:
                    stubs.append(f"module {ctype} (input DIODE); endmodule")
                else:
                    stubs.append(f"module {ctype} (); endmodule")
        elif ctype not in liberty_cells:
            missing_logic.append(ctype)

    if missing_logic:
        raise RuntimeError(
            f"Netlist instantiates {len(missing_logic)} non-physical cell type(s) missing from Liberty: "
            + ", ".join(missing_logic[:8])
        )

    return ("\n".join(stubs) + ("\n" if stubs else "")), physical_present


def make_yosys_script(
    rtl_path: pathlib.Path,
    netlist_path: pathlib.Path,
    liberty_path: pathlib.Path,
    stub_path: pathlib.Path | None,
    design: str,
    physical_types: list[str],
    equiv_induct_seq: int = 4,
) -> str:
    """Build Yosys script for inductive LEC with explicit post-`equiv_simple` and post-`equiv_induct` status."""
    delete_clause = ""
    if physical_types:
        targets = " ".join(f"t:{ct}" for ct in physical_types)
        delete_clause = f"delete {targets};\n"
    stub_clause = f"read_verilog {stub_path.as_posix()};\n" if stub_path is not None else ""
    return (
        f"read_verilog {rtl_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        "proc; flatten; opt; splitnets;\n"
        "design -stash gold;\n"
        f"read_liberty -ignore_miss_func -ignore_miss_dir -ignore_miss_data_latch {liberty_path.as_posix()};\n"
        f"{stub_clause}"
        f"read_verilog {netlist_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        f"{delete_clause}"
        "proc; flatten; opt; splitnets;\n"
        "design -stash gate;\n"
        f"design -copy-from gold -as gold {design};\n"
        f"design -copy-from gate -as gate {design};\n"
        "equiv_make gold gate equiv;\n"
        "hierarchy -top equiv;\n"
        "async2sync;\n"
        "equiv_struct;\n"
        "equiv_simple -undef;\n"
        "equiv_status;\n"
        f"equiv_induct -undef -seq {equiv_induct_seq};\n"
        "equiv_status;\n"
        "equiv_status -assert;\n"
    )


def make_base_case_script(
    rtl_path: pathlib.Path,
    netlist_path: pathlib.Path,
    liberty_path: pathlib.Path,
    stub_path: pathlib.Path | None,
    design: str,
    physical_types: list[str],
    base_cycles: int = 6,
) -> str:
    """Build Yosys script proving the base case from reset across ALL unproven `$equiv` cells."""
    delete_clause = ""
    if physical_types:
        targets = " ".join(f"t:{ct}" for ct in physical_types)
        delete_clause = f"delete {targets};\n"
    stub_clause = f"read_verilog {stub_path.as_posix()};\n" if stub_path is not None else ""
    return (
        f"read_verilog {rtl_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        "proc; flatten; opt; splitnets;\n"
        "design -stash gold;\n"
        f"read_liberty -ignore_miss_func -ignore_miss_dir -ignore_miss_data_latch {liberty_path.as_posix()};\n"
        f"{stub_clause}"
        f"read_verilog {netlist_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        f"{delete_clause}"
        "proc; flatten; opt; splitnets;\n"
        "design -stash gate;\n"
        f"design -copy-from gold -as gold {design};\n"
        f"design -copy-from gate -as gate {design};\n"
        "equiv_make gold gate equiv;\n"
        "hierarchy -top equiv;\n"
        "async2sync;\n"
        "equiv_struct;\n"
        "equiv_status;\n"
        "equiv_miter -assert -undef equiv_base equiv;\n"
        "stat equiv_base;\n"
        f"sat -seq {base_cycles} -enable_undef -set-def-inputs -set-at 1 rst_n 0 -prove-asserts -verify equiv_base;\n"
    )


def make_bmc_script(
    rtl_path: pathlib.Path,
    netlist_path: pathlib.Path,
    liberty_path: pathlib.Path,
    stub_path: pathlib.Path | None,
    design: str,
    physical_types: list[str],
    bmc_cycles: int = 10,
) -> str:
    """Build Yosys script for bounded primary-output equivalence from reset (`in_rst_n = 0` at step 1, free thereafter)."""
    delete_clause = ""
    if physical_types:
        targets = " ".join(f"t:{ct}" for ct in physical_types)
        delete_clause = f"delete {targets};\n"
    stub_clause = f"read_verilog {stub_path.as_posix()};\n" if stub_path is not None else ""
    return (
        f"read_verilog {rtl_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        "proc; flatten; opt; async2sync; opt;\n"
        "design -stash gold;\n"
        f"read_liberty -ignore_miss_func -ignore_miss_dir -ignore_miss_data_latch {liberty_path.as_posix()};\n"
        f"{stub_clause}"
        f"read_verilog {netlist_path.as_posix()};\n"
        f"hierarchy -check -top {design};\n"
        f"{delete_clause}"
        "proc; flatten; opt; async2sync; opt;\n"
        "design -stash gate;\n"
        f"design -copy-from gold -as gold {design};\n"
        f"design -copy-from gate -as gate {design};\n"
        "miter -equiv -flatten -make_assert -make_outputs gold gate miter;\n"
        "hierarchy -top miter;\n"
        "opt;\n"
        f"sat -seq {bmc_cycles} -enable_undef -set-def-inputs -set-at 1 in_rst_n 0 -prove trigger 0 -verify miter;\n"
    )


def parse_yosys_equiv_output(rc: int, out: str) -> dict[str, Any]:
    """Parse `equiv_status` summaries (post-`equiv_simple` and final) fail-closed."""
    found_matches = list(_EQUIV_FOUND_RE.finditer(out))
    summary_matches = list(_EQUIV_SUMMARY_RE.finditer(out))
    err_unproven_matches = list(_EQUIV_UNPROVEN_ERR_RE.finditer(out))

    total = int(found_matches[-1].group(1)) if found_matches else 0
    proven = int(summary_matches[-1].group(1)) if summary_matches else 0
    unproven = (
        int(summary_matches[-1].group(2))
        if summary_matches
        else (int(err_unproven_matches[-1].group(1)) if err_unproven_matches else 0)
    )
    if len(summary_matches) >= 2:
        simple_proven = int(summary_matches[0].group(1))
        induct_additional = max(0, proven - simple_proven)
    else:
        simple_proven = proven if not found_matches else 0
        induct_additional = max(0, proven - simple_proven)

    success_banner = "Equivalence successfully proven!" in out
    proved = rc == 0 and success_banner and total > 0 and proven == total and unproven == 0
    return {
        "proved": proved,
        "rc": rc,
        "equiv_cells_total": total,
        "equiv_cells_proven": proven,
        "equiv_cells_unproven": unproven,
        "equiv_simple_proven": simple_proven,
        "equiv_induct_additional": induct_additional,
        "success_banner": success_banner,
    }


def parse_yosys_base_case_output(rc: int, out: str) -> dict[str, Any]:
    """Parse Yosys `equiv_miter -assert -undef` + `sat -seq N -prove-asserts -verify` output fail-closed."""
    assert_matches = list(_STAT_ASSERT_RE.finditer(out))
    assert_cells = int(assert_matches[-1].group(1) or assert_matches[-1].group(2)) if assert_matches else 0
    proved = rc == 0 and assert_cells > 0 and "SAT proof finished - no model found: SUCCESS!" in out
    counterexample = (
        rc != 0
        and rc != 124
        and (
            "SAT proof finished - model found: FAIL!" in out
            or "ERROR: Called with -verify and proof did fail!" in out
        )
    )
    return {
        "proved": proved,
        "counterexample_found": counterexample,
        "assert_cells": assert_cells,
        "rc": rc,
    }


def parse_yosys_bmc_output(rc: int, out: str) -> dict[str, Any]:
    """Parse Yosys `sat -seq N -prove trigger 0 -verify` output fail-closed."""
    proved = rc == 0 and "SAT proof finished - no model found: SUCCESS!" in out
    counterexample = (
        rc != 0
        and rc != 124
        and (
            "SAT proof finished - model found: FAIL!" in out
            or "ERROR: Called with -verify and proof did fail!" in out
        )
    )
    return {
        "proved": proved,
        "counterexample_found": counterexample,
        "rc": rc,
    }


def _swap_first_comb_in_bucket(
    netlist_text: str,
    inst_regex: str,
    swap_pairs: tuple[tuple[str, str], ...] = _PIN_COMPATIBLE_SWAPS,
    exclude_instances: set[str] | None = None,
) -> tuple[str, str, str] | None:
    """Return (instance_name, description, mutated_netlist) for the first matching combinational cell."""
    excluded = exclude_instances or set()
    inst_re = re.compile(inst_regex)
    swap_map = dict(swap_pairs)
    for m in _CELL_INST_RE.finditer(netlist_text):
        ctype, inst = m.group(1), m.group(2)
        if ctype not in swap_map or inst in excluded:
            continue
        if inst_re.search(inst):
            dst = swap_map[ctype]
            mutated = netlist_text[: m.start(1)] + dst + netlist_text[m.end(1) :]
            return inst, f"Swapped {ctype} -> {dst} on {inst}", mutated
    return None


def _flip_first_ff_reset(
    netlist_text: str,
    inst_regex: str,
    exclude_instances: set[str] | None = None,
) -> tuple[str, str, str] | None:
    """Return (instance_name, description, mutated_netlist) flipping dfrtp_* (.RESET_B) -> dfstp_* (.SET_B)."""
    excluded = exclude_instances or set()
    inst_re = re.compile(inst_regex)
    for m in _CELL_INST_RE.finditer(netlist_text):
        ctype, inst, body = m.group(1), m.group(2), m.group(3)
        dm = re.fullmatch(r"sky130_fd_sc_hd__dfrtp_([124])", ctype)
        if not dm or inst in excluded or not inst_re.search(inst):
            continue
        if ".RESET_B(" not in body:
            continue
        dst = f"sky130_fd_sc_hd__dfstp_{dm.group(1)}"
        new_body = body.replace(".RESET_B(", ".SET_B(", 1)
        mutated = (
            netlist_text[: m.start(1)]
            + dst
            + netlist_text[m.end(1) : m.start(3)]
            + new_body
            + netlist_text[m.end(3) :]
        )
        return inst, f"Flipped async reset -> set ({ctype} -> {dst}) on {inst}", mutated
    return None


def generate_negative_control_mutants(netlist_text: str) -> list[dict[str, str]]:
    """
    Generate a diverse deterministic suite of real post-PnR SKY130A netlist mutants spanning
    `pp_mac61_seq_datapath`, `pp_vault_gate`, `pp_pmp_lock_byte`, and `control`.

    Each entry has keys: `id`, `bucket`, `instance`, `description`, `netlist`, and `bmc_target` ("1" or "").
    """
    mutants: list[dict[str, str]] = []
    used_insts: set[str] = set()

    def add_comb(mid: str, bucket: str, inst_regex: str, bmc: bool = False) -> None:
        hit = _swap_first_comb_in_bucket(netlist_text, inst_regex, exclude_instances=used_insts)
        if hit is not None:
            inst, desc, mut_nl = hit
            used_insts.add(inst)
            mutants.append(
                {
                    "id": mid,
                    "bucket": bucket,
                    "instance": inst,
                    "description": desc,
                    "netlist": mut_nl,
                    "bmc_target": "1" if bmc else "",
                }
            )

    def add_ff(mid: str, bucket: str, inst_regex: str, bmc: bool = False) -> None:
        hit = _flip_first_ff_reset(netlist_text, inst_regex, exclude_instances=used_insts)
        if hit is not None:
            inst, desc, mut_nl = hit
            used_insts.add(inst)
            mutants.append(
                {
                    "id": mid,
                    "bucket": bucket,
                    "instance": inst,
                    "description": desc,
                    "netlist": mut_nl,
                    "bmc_target": "1" if bmc else "",
                }
            )

    # 1-6: Actual pp_mac61_seq datapath cells (low-bit comb, high-bit Mersenne-fold comb,
    #      bit-0 reset flop, msg_reg shift/input comb, msg_reg[10] internal reset-polarity
    #      flop, and mac_ok tag-comparator gate)
    add_comb("dp_mac_tag_low_comb", "pp_mac61_seq_datapath", r"mac_tag\[[0-9]\]")
    add_comb("dp_mac_tag_high_comb", "pp_mac61_seq_datapath", r"mac_tag\[(?:[1-5][0-9]|6[0-2])\]")
    add_ff("dp_mac_tag0_reset_flip", "pp_mac61_seq_datapath", r"mac_tag\[0\]", bmc=True)
    add_comb("dp_msg_reg_comb", "pp_mac61_seq_datapath", r"msg_reg\[")
    add_ff("dp_msg_reg10_reset_flip", "pp_mac61_seq_datapath", r"msg_reg\[10\]", bmc=True)
    add_comb("dp_mac_ok_comparator", "pp_mac61_seq_datapath", r"mac_ok_")

    # 7-8: pp_vault_gate security-gate cells (vault_we / vault_zeroize_en / in_vault)
    add_comb("sec_vault_gate_we", "pp_vault_gate", r"u_vgate\.vault_we")
    add_comb("sec_vault_gate_decode", "pp_vault_gate", r"(?:in_vault|u_vgate\.vault_zeroize_en|u_vgate\.vault_ce)")

    # 9: pp_pmp_lock_byte security flop (pmp_locked reset polarity)
    add_ff("sec_pmp_lock_reset_flip", "pp_pmp_lock_byte", r"pmp_locked", bmc=True)

    # 10: Control flop (mac_done reset polarity)
    add_ff("ctrl_mac_done_reset_flip", "control", r"mac_done")

    # Fallback for tiny synthetic unit-test netlists
    if not mutants:
        add_comb("comb_gate_swap", "generic_comb", r".")
        add_ff("ff_reset_to_set", "generic_ff", r".", bmc=True)
    elif not any(m["bmc_target"] for m in mutants):
        mutants[0]["bmc_target"] = "1"

    return mutants


def run_yosys(yosys_bin: str, script_text: str, timeout: int) -> tuple[int, str, float]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [yosys_bin, "-p", script_text],
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        return proc.returncode, proc.stdout, round(time.monotonic() - t0, 3)
    except subprocess.TimeoutExpired as exc:
        return 124, f"TIMEOUT after {timeout}s\n{exc.stdout or ''}", round(time.monotonic() - t0, 3)


def get_yosys_version(yosys_bin: str) -> str:
    try:
        proc = subprocess.run(
            [yosys_bin, "-V"],
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=15,
        )
        first = proc.stdout.strip().splitlines()[0] if proc.stdout.strip() else ""
        return scrub(first)[:160]
    except Exception:
        return ""


def run_lec(
    *,
    rtl_path: pathlib.Path,
    netlist_path: pathlib.Path,
    liberty_path: pathlib.Path,
    design: str,
    yosys_bin: str,
    mutant_test: bool = False,
    timeout: int = 180,
    equiv_induct_seq: int = 4,
    base_cycles: int = 6,
    bmc_cycles: int = 10,
    work_dir: pathlib.Path | None = None,
) -> tuple[int, dict[str, Any]]:
    if base_cycles < equiv_induct_seq + 1:
        raise ValueError(
            f"base_cycles ({base_cycles}) must be at least equiv_induct_seq + 1 ({equiv_induct_seq + 1})"
        )
    netlist_text = netlist_path.read_text(encoding="utf-8")
    total_insts, ports_by_type = inspect_netlist_cells(netlist_text)
    if total_insts == 0:
        raise RuntimeError(f"Post-PnR netlist {netlist_path.name} contains 0 SKY130 standard cell instances")

    liberty_cells = parse_liberty_cell_names(liberty_path)
    if not liberty_cells:
        raise RuntimeError(f"No Liberty cell definitions parsed from {liberty_path.name}")

    stub_text, physical_types = build_physical_stubs(ports_by_type, liberty_cells)
    yosys_ver = get_yosys_version(yosys_bin)

    tmp_kwargs: dict[str, Any] = {"prefix": "sky130_lec_"}
    if work_dir is not None:
        work_dir.mkdir(parents=True, exist_ok=True)
        tmp_kwargs["dir"] = str(work_dir)
    with tempfile.TemporaryDirectory(**tmp_kwargs) as tmp_dir:
        tmp = pathlib.Path(tmp_dir)
        stub_path: pathlib.Path | None = None
        if stub_text:
            stub_path = tmp / "sky130_phys_stubs.v"
            stub_path.write_text(stub_text, encoding="utf-8")

        # 1. Inductive equivalence (equiv_simple + equiv_induct)
        ys = make_yosys_script(
            rtl_path=rtl_path,
            netlist_path=netlist_path,
            liberty_path=liberty_path,
            stub_path=stub_path,
            design=design,
            physical_types=physical_types,
            equiv_induct_seq=equiv_induct_seq,
        )
        rc, out, dt_s = run_yosys(yosys_bin, ys, timeout)
        parsed = parse_yosys_equiv_output(rc, out)

        # 2. Exact base-case equivalence from reset across ALL unproven `$equiv` cells
        ys_base = make_base_case_script(
            rtl_path=rtl_path,
            netlist_path=netlist_path,
            liberty_path=liberty_path,
            stub_path=stub_path,
            design=design,
            physical_types=physical_types,
            base_cycles=base_cycles,
        )
        rc_base, out_base, dt_base = run_yosys(yosys_bin, ys_base, timeout)
        parsed_base = parse_yosys_base_case_output(rc_base, out_base)

        # 3. Bounded primary-output equivalence from reset across a full MAC run (miter + sat -seq)
        ys_bmc = make_bmc_script(
            rtl_path=rtl_path,
            netlist_path=netlist_path,
            liberty_path=liberty_path,
            stub_path=stub_path,
            design=design,
            physical_types=physical_types,
            bmc_cycles=bmc_cycles,
        )
        rc_bmc, out_bmc, dt_bmc = run_yosys(yosys_bin, ys_bmc, timeout)
        parsed_bmc = parse_yosys_bmc_output(rc_bmc, out_bmc)

        all_proved = parsed["proved"] and parsed_base["proved"] and parsed_bmc["proved"]

        result: dict[str, Any] = {
            "generated_at_utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "status": "proved_equiv" if all_proved else "fail",
            "mutant_control": "skipped" if not mutant_test else "not_run",
            "base_case_status": "proved" if parsed_base["proved"] else "fail",
            "base_case_cycles": base_cycles,
            "base_case_assert_cells": parsed_base["assert_cells"],
            "base_case_elapsed_s": dt_base,
            "base_case_mutant_control": "skipped" if not mutant_test else "not_run",
            "bmc_status": "proved" if parsed_bmc["proved"] else "fail",
            "bmc_reset_cycles": bmc_cycles,
            "bmc_elapsed_s": dt_bmc,
            "bmc_mutant_control": "skipped" if not mutant_test else "not_run",
            "design_name": design,
            "method": "yosys_liberty_equiv_induct_plus_equiv_miter_base_plus_sat_bmc",
            "yosys_version": yosys_ver,
            "rtl_file": rtl_path.name,
            "rtl_sha256": sha256_file(rtl_path),
            "netlist_file": netlist_path.name,
            "netlist_sha256": sha256_file(netlist_path),
            "liberty_file": liberty_path.name,
            "liberty_sha256": sha256_file(liberty_path),
            "netlist_cell_instances": total_insts,
            "netlist_unique_cell_types": len(ports_by_type),
            "physical_only_stripped_types": physical_types,
            "equiv_cells_total": parsed["equiv_cells_total"],
            "equiv_cells_proven": parsed["equiv_cells_proven"],
            "equiv_cells_unproven": parsed["equiv_cells_unproven"],
            "equiv_simple_proven": parsed["equiv_simple_proven"],
            "equiv_induct_additional": parsed["equiv_induct_additional"],
            "equiv_induct_seq": equiv_induct_seq,
            "elapsed_s": dt_s,
            "mutants_killed": 0,
            "mutants_total": 0,
            "mutants": [],
            "base_case_mutants": [],
            "bmc_mutants": [],
        }
        if not parsed["proved"]:
            err_lines = [ln.strip() for ln in out.splitlines() if "ERROR:" in ln or "unproven" in ln]
            result["diagnostic"] = scrub("; ".join(err_lines[-4:]) or out.strip()[-300:])[:400]
            return 1, result
        if not parsed_base["proved"]:
            err_lines = [ln.strip() for ln in out_base.splitlines() if "ERROR:" in ln or "FAIL" in ln]
            result["diagnostic"] = "equiv_miter base case failed: " + scrub("; ".join(err_lines[-4:]) or out_base.strip()[-300:])[:360]
            return 1, result
        if not parsed_bmc["proved"]:
            err_lines = [ln.strip() for ln in out_bmc.splitlines() if "ERROR:" in ln or "FAIL" in ln]
            result["diagnostic"] = "BMC reset output miter failed: " + scrub("; ".join(err_lines[-4:]) or out_bmc.strip()[-300:])[:360]
            return 1, result

        if mutant_test:
            mutants = generate_negative_control_mutants(netlist_text)
            if not mutants:
                result["mutant_control"] = "failed"
                result["base_case_mutant_control"] = "failed"
                result["bmc_mutant_control"] = "failed"
                result["diagnostic"] = "No negative-control mutation site found in netlist"
                return 1, result

            all_killed = True
            mutant_records: list[dict[str, Any]] = []
            base_records: list[dict[str, Any]] = []
            all_base_killed = True
            bmc_records: list[dict[str, Any]] = []
            all_bmc_killed = True

            for mut in mutants:
                mid = mut["id"]
                mut_text = mut["netlist"]
                mut_path = tmp / f"mutant_{mid}.nl.v"
                mut_path.write_text(mut_text, encoding="utf-8")
                # Validate that mutant cell types are all present in Liberty (no fake missing-cell kill!)
                _, mut_ports = inspect_netlist_cells(mut_text)
                mut_stub_text, mut_phys = build_physical_stubs(mut_ports, liberty_cells)
                mut_stub_path: pathlib.Path | None = None
                if mut_stub_text:
                    mut_stub_path = tmp / f"stubs_{mid}.v"
                    mut_stub_path.write_text(mut_stub_text, encoding="utf-8")

                ys_m = make_yosys_script(
                    rtl_path=rtl_path,
                    netlist_path=mut_path,
                    liberty_path=liberty_path,
                    stub_path=mut_stub_path,
                    design=design,
                    physical_types=mut_phys,
                    equiv_induct_seq=equiv_induct_seq,
                )
                rc_m, out_m, dt_m = run_yosys(yosys_bin, ys_m, timeout)
                parsed_m = parse_yosys_equiv_output(rc_m, out_m)
                killed = (
                    rc_m != 0
                    and rc_m != 124
                    and not parsed_m["proved"]
                    and parsed_m["equiv_cells_unproven"] >= 1
                )
                if not killed:
                    all_killed = False
                rec: dict[str, Any] = {
                    "id": mid,
                    "bucket": mut["bucket"],
                    "instance": mut["instance"],
                    "killed": killed,
                    "equiv_cells_total": parsed_m["equiv_cells_total"],
                    "equiv_cells_proven": parsed_m["equiv_cells_proven"],
                    "equiv_cells_unproven": parsed_m["equiv_cells_unproven"],
                    "elapsed_s": dt_m,
                    "description": mut["description"],
                }
                if not killed:
                    rec["diagnostic"] = scrub(out_m.strip()[-300:])
                mutant_records.append(rec)

                if mut["bmc_target"]:
                    ys_mbase = make_base_case_script(
                        rtl_path=rtl_path,
                        netlist_path=mut_path,
                        liberty_path=liberty_path,
                        stub_path=mut_stub_path,
                        design=design,
                        physical_types=mut_phys,
                        base_cycles=base_cycles,
                    )
                    rc_mbase, out_mbase, dt_mbase = run_yosys(yosys_bin, ys_mbase, timeout)
                    parsed_mbase = parse_yosys_base_case_output(rc_mbase, out_mbase)
                    base_killed = parsed_mbase["counterexample_found"] and not parsed_mbase["proved"]
                    if not base_killed:
                        all_base_killed = False
                    baserec: dict[str, Any] = {
                        "id": mid,
                        "bucket": mut["bucket"],
                        "instance": mut["instance"],
                        "killed": base_killed,
                        "base_case_cycles": base_cycles,
                        "base_case_assert_cells": parsed_mbase["assert_cells"],
                        "elapsed_s": dt_mbase,
                        "description": mut["description"],
                    }
                    if not base_killed:
                        baserec["diagnostic"] = scrub(out_mbase.strip()[-300:])
                    base_records.append(baserec)

                    ys_mb = make_bmc_script(
                        rtl_path=rtl_path,
                        netlist_path=mut_path,
                        liberty_path=liberty_path,
                        stub_path=mut_stub_path,
                        design=design,
                        physical_types=mut_phys,
                        bmc_cycles=bmc_cycles,
                    )
                    rc_mb, out_mb, dt_mb = run_yosys(yosys_bin, ys_mb, timeout)
                    parsed_mb = parse_yosys_bmc_output(rc_mb, out_mb)
                    bmc_killed = parsed_mb["counterexample_found"] and not parsed_mb["proved"]
                    if not bmc_killed:
                        all_bmc_killed = False
                    brec: dict[str, Any] = {
                        "id": mid,
                        "bucket": mut["bucket"],
                        "instance": mut["instance"],
                        "killed": bmc_killed,
                        "bmc_reset_cycles": bmc_cycles,
                        "elapsed_s": dt_mb,
                        "description": mut["description"],
                    }
                    if not bmc_killed:
                        brec["diagnostic"] = scrub(out_mb.strip()[-300:])
                    bmc_records.append(brec)

            result["mutants"] = mutant_records
            result["mutants_killed"] = sum(1 for m in mutant_records if m["killed"])
            result["mutants_total"] = len(mutant_records)
            result["mutant_control"] = "killed" if all_killed else "failed"
            result["base_case_mutants"] = base_records
            result["base_case_mutant_control"] = "killed" if (base_records and all_base_killed) else "failed"
            result["bmc_mutants"] = bmc_records
            result["bmc_mutant_control"] = "killed" if (bmc_records and all_bmc_killed) else "failed"
            if not all_killed or not base_records or not all_base_killed or not bmc_records or not all_bmc_killed:
                return 1, result

        return 0, result


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="SKY130A Post-PnR Gate-Level Netlist vs RTL Formal Equivalence (Yosys)"
    )
    ap.add_argument("--rtl", default="rtl/physproof_soc.v", help="Gold RTL Verilog path")
    ap.add_argument("--run-dir", default="runs/sky130_guard", help="LibreLane run directory")
    ap.add_argument("--design", default="tt_um_physproof_guard", help="Top module name")
    ap.add_argument("--netlist", default="", help="Explicit post-PnR gate-level netlist (.nl.v) path")
    ap.add_argument("--liberty", default="", help="Explicit SKY130A Liberty (.lib) file path")
    ap.add_argument("--yosys", default="", help="Explicit yosys binary path")
    ap.add_argument("--out", default="build/sky130_lec.json", help="Output JSON report path")
    ap.add_argument(
        "--mutant-test",
        action="store_true",
        help="Also run diverse negative-control netlist mutants (LEC + reset BMC) and require every mutant to be killed",
    )
    ap.add_argument("--seq", type=int, default=4, help="Max induction depth for equiv_induct (default: 4)")
    ap.add_argument(
        "--base-cycles",
        type=int,
        default=6,
        help="Exact equiv_miter base-case cycles from reset on all $equiv cells (default: 6)",
    )
    ap.add_argument(
        "--bmc-cycles",
        type=int,
        default=10,
        help="Bounded primary-output reset BMC cycles for sat -seq (default: 10)",
    )
    ap.add_argument("--timeout", type=int, default=180, help="Per-run Yosys timeout in seconds")
    args = ap.parse_args(argv)

    rtl_path = pathlib.Path(args.rtl)
    if not rtl_path.is_absolute() and not rtl_path.is_file():
        rtl_path = ROOT / rtl_path
    if not rtl_path.is_file():
        print(f"ERROR: Gold RTL file not found: {rtl_path}", file=sys.stderr)
        return 2

    run_dir = pathlib.Path(args.run_dir)
    if not run_dir.is_absolute() and not run_dir.is_dir():
        run_dir = ROOT / run_dir

    if args.netlist:
        netlist_path = pathlib.Path(args.netlist)
        if not netlist_path.is_absolute() and not netlist_path.is_file():
            netlist_path = ROOT / netlist_path
    else:
        netlist_path = run_dir / "final" / "nl" / f"{args.design}.nl.v"
    if not netlist_path.is_file():
        print(f"ERROR: Post-PnR gate-level netlist not found: {netlist_path}", file=sys.stderr)
        return 2

    try:
        liberty_path = discover_liberty_path(run_dir, args.liberty)
    except SystemExit as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    yosys_bin = args.yosys or shutil.which("yosys") or ""
    if not yosys_bin or not pathlib.Path(yosys_bin).is_file():
        print("ERROR: `yosys` binary not found in PATH (pass --yosys)", file=sys.stderr)
        return 2

    out_path = pathlib.Path(args.out)
    if not out_path.is_absolute():
        out_path = ROOT / out_path

    try:
        rc, report = run_lec(
            rtl_path=rtl_path,
            netlist_path=netlist_path,
            liberty_path=liberty_path,
            design=args.design,
            yosys_bin=yosys_bin,
            mutant_test=args.mutant_test,
            timeout=args.timeout,
            equiv_induct_seq=args.seq,
            base_cycles=args.base_cycles,
            bmc_cycles=args.bmc_cycles,
            work_dir=out_path.parent,
        )
    except Exception as exc:
        print(f"ERROR: SKY130A netlist LEC aborted: {scrub(str(exc))}", file=sys.stderr)
        return 2

    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    mut_summary = (
        f" · LEC mutants={report['mutants_killed']}/{report['mutants_total']} ({report['mutant_control']})"
        f" · base-case mutants={sum(1 for m in report['base_case_mutants'] if m['killed'])}/{len(report['base_case_mutants'])} ({report['base_case_mutant_control']})"
        f" · BMC mutants={sum(1 for m in report['bmc_mutants'] if m['killed'])}/{len(report['bmc_mutants'])} ({report['bmc_mutant_control']})"
        if args.mutant_test
        else ""
    )
    print(
        f"[sky130-lec] Yosys {report['status'].upper()}: {report['design_name']} "
        f"({report['equiv_cells_proven']}/{report['equiv_cells_total']} $equiv: "
        f"{report['equiv_simple_proven']} simple + {report['equiv_induct_additional']} induct, "
        f"equiv_miter base {report['base_case_cycles']}cyc {report['base_case_assert_cells']} $assert {report['base_case_status'].upper()}, "
        f"BMC {report['bmc_reset_cycles']}cyc {report['bmc_status'].upper()}, "
        f"{report['netlist_cell_instances']} SKY130 cells, "
        f"{report['elapsed_s']}s + {report['base_case_elapsed_s']}s + {report['bmc_elapsed_s']}s){mut_summary}"
    )
    if rc != 0:
        print(json.dumps(report, indent=2), file=sys.stderr)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
