#!/usr/bin/env python3
"""Zero-Dependency PhysProof Metal (`physproof-system/metal/`) -> PhysProof Live `metal-status.json` Generator & Publisher.

Pure Python >= 3.11 standard library (zero third-party packages, zero PII, zero local
user paths or hostnames).

Emits canonical `schema: "vm-status-v1"` JSON with three kinds of values:

- `gates`, `isas[].status` and `subsystems[].status` come from the result files that
  `record_evidence.py` and `qemu_boots.py` write. A gate without a result file for the
  present source is `not_run`; `gate_evidence` says what each state is based on.
- `metrics` holds only numbers measured in the present tree or in those results.
- `recorded_metrics` holds numbers of past runs as `{value, recorded, date, receipt}`.
  The receipt under `docs/metal/` must contain the number.

With `--publish` the file is uploaded (`PUT /`, `X-PhysProof-File: metal-status.json`) to
`https://physproof.thisness.us`.
"""
from __future__ import annotations

import argparse
import ast
import datetime as _dt
import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib
import urllib.request
from typing import Any

import record_evidence
from qemu_boots import EVIDENCE_NAME as QEMU_EVIDENCE, RV64_BOOTS

SCHEMA_VERSION = "vm-status-v1"
DEFAULT_PUBLISH_URL = "https://physproof.thisness.us"
STATUS_FILENAME = "metal-status.json"

METAL_ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO_ROOT = METAL_ROOT.parent

FORBIDDEN_PII_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"[A-Za-z]:\\Users\\", re.IGNORECASE),
    re.compile(r"/Users/[A-Za-z0-9._-]+"),
    re.compile(r"/home/[A-Za-z0-9._-]+"),
    re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b"),
    re.compile(r"\b100\.\d{1,3}\.\d{1,3}\.\d{1,3}\b"),
    re.compile(r"\b192\.168\.\d{1,3}\.\d{1,3}\b"),
)


def assert_zero_pii(text: str) -> None:
    """Fail closed if any forbidden path, email, or private/tailnet IP appears."""
    for rx in FORBIDDEN_PII_PATTERNS:
        m = rx.search(text)
        if m:
            raise ValueError(f"Zero-PII guard blocked payload containing {m.group(0)!r}")


def _git_rev_parse(repo_root: pathlib.Path, *args: str) -> str:
    proc = subprocess.run(
        ["git", "-C", str(repo_root), "rev-parse", *args],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0:
        out = proc.stdout.strip()
        if re.fullmatch(r"[0-9a-fA-F]{7,40}", out):
            return out.lower()
    return "0000000" if "--short" in args else ("0" * 40)


STAGE0_TCB_VERIFIER_CRATES = (
    "vm-pcbm-format",
    "vm-pcbm-auth",
    "stage0-lrat-check",
    "vm-isa-rv64",
    "vm-stage0",
)


def _count_rust_sloc(src: str) -> int:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "*":
                depth += 1
                i += 2
            elif ch == "*" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
            elif ch == '"':
                in_str = False
                i += 1
            else:
                i += 1
            continue
        if ch == "/" and nxt == "*":
            depth = 1
            i += 2
        elif ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                i += 1
        elif ch == '"':
            in_str = True
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1
    return sum(1 for ln in "".join(out).splitlines() if ln.strip())


def _measure_stage0_tcb_sloc(metal_root: pathlib.Path) -> tuple[int, dict[str, int]]:
    per_crate: dict[str, int] = {}
    total = 0
    for crate in STAGE0_TCB_VERIFIER_CRATES:
        src_dir = metal_root / "tcb" / crate / "src"
        c_sloc = 0
        if src_dir.is_dir():
            for rs in sorted(src_dir.rglob("*.rs")):
                c_sloc += _count_rust_sloc(rs.read_text(encoding="utf-8", errors="replace"))
        per_crate[crate] = c_sloc
        total += c_sloc
    return total, per_crate


def _count_crates(metal_root: pathlib.Path) -> int:
    total = 0
    for group in ("tcb", "experimental", "synth", "integration"):
        grp_dir = metal_root / group
        if grp_dir.is_dir():
            total += sum(
                1
                for entry in grp_dir.iterdir()
                if entry.is_dir() and (entry / "Cargo.toml").is_file()
            )
    return total


def _read_rom_bytes(path: pathlib.Path) -> int | None:
    """Return measured ROM byte size on disk, or None if not built (no silent fallbacks)."""
    try:
        if path.is_file():
            sz = path.stat().st_size
            if sz > 0:
                return int(sz)
    except OSError:
        pass
    return None


def count_external_deps(metal_root: pathlib.Path) -> int:
    """Dependencies in the `metal/` manifests that are not path dependencies."""
    total = 0
    for manifest in [metal_root / "Cargo.toml", *metal_root.glob("*/*/Cargo.toml")]:
        doc = tomllib.loads(manifest.read_text(encoding="utf-8"))
        for table in (doc, doc.get("workspace", {}), *doc.get("target", {}).values()):
            for kind in ("dependencies", "dev-dependencies", "build-dependencies"):
                specs = table.get(kind, {}).values()
                total += sum(1 for d in specs if not (isinstance(d, dict) and ("path" in d or d.get("workspace"))))
    return total


def _count_loc(*src_dirs: pathlib.Path) -> int:
    return sum(len(f.read_text(encoding="utf-8").splitlines()) for d in src_dirs for f in d.rglob("*.rs"))


def rust_usize_const(name: str, *src_dirs: pathlib.Path) -> int:
    """Value of `pub const NAME: usize = ...;`, where the expression uses +, * and other such constants.

    The first directory that defines a constant wins, so pass the crate itself before its dependencies.
    """
    for src_dir in src_dirs:
        for path in sorted(src_dir.rglob("*.rs")):
            m = re.search(rf"^pub const {name}: usize\s*=\s*([^;]+);", path.read_text(encoding="utf-8"), re.MULTILINE)
            if m:
                return _eval_usize(ast.parse(m[1].strip(), mode="eval").body, src_dirs)
    raise ValueError(f"no `pub const {name}: usize` under {', '.join(d.parent.name for d in src_dirs)}")


def _eval_usize(node: ast.expr, src_dirs: tuple[pathlib.Path, ...]) -> int:
    match node:
        case ast.Constant(value=int(value)):
            return value
        case ast.Name(id=name):
            return rust_usize_const(name, *src_dirs)
        case ast.BinOp(left=left, op=ast.Add(), right=right):
            return _eval_usize(left, src_dirs) + _eval_usize(right, src_dirs)
        case ast.BinOp(left=left, op=ast.Mult(), right=right):
            return _eval_usize(left, src_dirs) * _eval_usize(right, src_dirs)
    raise ValueError(f"unsupported constant expression: {ast.dump(node)}")


# --- What the present run observed ------------------------------------------------------------------

PASS, FAIL, NOT_RUN = "pass", "fail", "not_run"
State = tuple[str, str]  # status and the reason for it


def _combine(*states: State) -> State:
    """The worst state decides; its reason is given alone, reasons for a pass are joined."""
    for status in (FAIL, NOT_RUN):
        if reasons := [reason for st, reason in states if st == status]:
            return status, "; ".join(reasons)
    return PASS, "; ".join(reason for _, reason in states)


class Evidence:
    """The result files of `record_evidence.py`, accepted only for the present source state."""

    def __init__(self, directory: pathlib.Path, source: dict[str, str | None]) -> None:
        self.directory, self.source = directory, source

    def load(self, name: str) -> tuple[State, dict[str, Any]]:
        path = self.directory / f"{name}.json"
        if not path.is_file():
            return (NOT_RUN, f"no result of `{name}`"), {}
        doc = json.loads(path.read_text(encoding="utf-8"))
        if doc.get("schema") != record_evidence.SCHEMA or doc.get("name") != name:
            return (FAIL, f"unreadable result of `{name}`"), {}
        if not self.source["commit"] or doc.get("source") != self.source:
            return (NOT_RUN, f"the result of `{name}` is for other source"), {}
        if doc.get("exit_code") != 0:
            return (FAIL, f"`{doc.get('command')}` exited with {doc.get('exit_code')}"), doc
        return (PASS, f"`{doc.get('command')}` succeeded"), doc

    def command(self, name: str) -> State:
        return self.load(name)[0]

    def cargo_tests(self, *targets: str) -> State:
        """Each named test program of the workspace ran, with at least one test and no failure."""
        state, doc = self.load("cargo-test")
        if state[0] != PASS:
            return state
        results = doc.get("cargo_tests", {})
        states: list[State] = []
        for target in targets:
            res = results.get(target)
            if not res or res["passed"] + res["failed"] == 0:
                states.append((NOT_RUN, f"no test ran in {target}"))
            elif res["failed"]:
                states.append((FAIL, f"{target}: {res['failed']} failed"))
            else:
                states.append((PASS, f"{target}: {res['passed']} passed"))
        return _combine(*states)

    def fuzz_tests(self, crate_dir: pathlib.Path) -> State:
        """The `tests/*fuzz*.rs` programs of a crate."""
        targets = sorted(p.stem for p in (crate_dir / "tests").glob("*fuzz*.rs"))
        if not targets:
            return NOT_RUN, f"{crate_dir.name} has no fuzz test"
        return self.cargo_tests(*targets)

    def passed_test(self, target: str, test: str) -> bool:
        return test in self.load("cargo-test")[1].get("cargo_tests", {}).get(target, {}).get("passed_tests", [])

    def qemu_boots(self, *images: str) -> State:
        state, doc = self.load(QEMU_EVIDENCE)
        if not doc:
            return state
        states: list[State] = []
        for image in images:
            boot = doc.get("boots", {}).get(image)
            if boot is None:
                states.append((NOT_RUN, f"{image} was not booted"))
            elif boot["status"] != PASS:
                states.append((FAIL, f"{image}: missing {boot['missing']}, errors {boot['errors']}"))
            else:
                states.append((PASS, f"{image} booted and printed all tokens"))
        return _combine(*states)


# --- What earlier runs measured ---------------------------------------------------------------------

_SCALE = ("2026-12-17", "docs/metal/X86_64_BBC_AND_U3_SCALE_RECEIPT.md")
_QTEST = ("2026-12-18", "docs/metal/BARE_METAL_FLIGHT_AND_QTEST_BBC_RECEIPT.md")
RECORDED_METRICS: dict[str, tuple[int, tuple[str, str]]] = {
    "smt_fuzz_total": (100_000, _SCALE),
    "smt_fuzz_disagreements": (0, _SCALE),
    "smt_lrat_verified": (53_144, _SCALE),
    "smt_lrat_steps": (6_553_590, _SCALE),
    "trace2fsm_walks": (100_000, _SCALE),
    "trace2fsm_steps": (1_743_878, _SCALE),
    "trace2fsm_mismatches": (0, _SCALE),
    "trace2fsm_qtest_ops": (1_312_607, _QTEST),
    "trace2fsm_dma_completions": (7_389, _QTEST),
}


def recorded_metrics(repo_root: pathlib.Path) -> dict[str, dict[str, Any]]:
    out = {}
    for key, (value, (date, receipt)) in RECORDED_METRICS.items():
        path = repo_root / receipt
        if not path.is_file() or not re.search(rf"(?<![\d,.]){value:,}(?![\d,]|\.\d)", path.read_text(encoding="utf-8")):
            raise ValueError(f"{receipt} does not contain the recorded {key} = {value:,}")
        out[key] = {"value": value, "recorded": True, "date": date, "receipt": receipt}
    return out


ALLOWED_ISOLATION_MODES: frozenset[str] = frozenset(
    {
        "hardware_pmp_qemu",
        "hardware_pmp_silicon",
        "hardware_stage2_qemu",
        "hardware_stage2_silicon",
        "prototype_unisolated",
    }
)


def _resolve_sync_token() -> str:
    """Resolve PhysProof sync token (`PHYSPROOF_SYNC_TOKEN` / `SYNC_TOKEN` or 1Password Bot vault)."""
    for env_k in ("PHYSPROOF_SYNC_TOKEN", "SYNC_TOKEN"):
        val = (os.environ.get(env_k) or "").strip()
        if val:
            return val
    proc = subprocess.run(
        [
            "op",
            "item",
            "get",
            "PhysProof Live Secrets (physproof.thisness.us)",
            "--vault",
            "Bot",
            "--format",
            "json",
        ],
        stdin=subprocess.DEVNULL,
        capture_output=True,
        text=True,
        check=False,
    )
    if proc.returncode == 0 and proc.stdout:
        doc = json.loads(proc.stdout)
        for preferred in (("SYNC_TOKEN", "PHYSPROOF_SYNC_TOKEN", "sync_token", "physproof_sync_token"),):
            for field in doc.get("fields") or []:
                lbl = str(field.get("label") or "").strip().upper()
                fid = str(field.get("id") or "").strip().lower()
                if lbl in preferred or fid in preferred:
                    val = str(field.get("value") or "").strip()
                    if val:
                        return val
    raise RuntimeError(
        "Missing PHYSPROOF_SYNC_TOKEN / SYNC_TOKEN (set env var or configure op Bot vault)"
    )


def build_metal_status(
    *,
    repo_root: pathlib.Path = REPO_ROOT,
    metal_root: pathlib.Path = METAL_ROOT,
    evidence_dir: pathlib.Path = record_evidence.EVIDENCE_DIR,
    generated_utc: str | None = None,
) -> dict[str, Any]:
    """Build canonical `vm-status-v1` status document from consolidated `physproof-system/metal/`."""
    ts_utc = (
        generated_utc
        if generated_utc is not None
        else _dt.datetime.now(_dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    )
    commit_full = _git_rev_parse(repo_root, "HEAD")
    commit_short = _git_rev_parse(repo_root, "--short", "HEAD")
    crate_count = _count_crates(metal_root)
    stage0_tcb_sloc, stage0_tcb_by_crate = _measure_stage0_tcb_sloc(metal_root)

    rv64_rom_bytes = _read_rom_bytes(
        metal_root / "tcb" / "vm-stage0" / "build" / "stage0-rv64.bin"
    )
    aarch64_rom_bytes = _read_rom_bytes(
        metal_root / "experimental" / "vm-stage0-aarch64" / "build" / "stage0-aarch64.bin"
    )
    x86_64_rom_bytes = _read_rom_bytes(
        metal_root / "experimental" / "vm-stage0-x86_64" / "build" / "stage0-x86_64.bin"
    )

    source = record_evidence.source_state()
    ev = Evidence(evidence_dir, source)
    recorded = recorded_metrics(repo_root)

    auth = ev.cargo_tests("pcbm_auth")
    vcg = ev.cargo_tests("pcbm_rv64_vertical_slice")
    lrat = ev.cargo_tests("stage0_lrat_check", "lrat_checker")
    boots = ev.qemu_boots(*RV64_BOOTS)
    noetheron = ev.cargo_tests("bdag_suite", "edag_suite", "noetheron_mutant_kill_40")
    smt = ev.cargo_tests("smt_suite")
    trace = ev.cargo_tests("vm_trace_learn", "lstar_suite", "vmt_format")
    gate_states: dict[str, State] = {
        "build": _combine(
            ev.command("cargo-test"),
            ev.command("build-stage0"),
            (PASS, f"stage0-rv64.bin is {rv64_rom_bytes} B") if rv64_rom_bytes else (NOT_RUN, "no stage0-rv64.bin"),
        ),
        "vcg_fuzz": _combine(vcg, ev.fuzz_tests(metal_root / "synth" / "vm-rv64-emu")),
        "lrat": lrat,
        "qemu_boot": boots,
        "lean_nanoda": (NOT_RUN, "this workflow runs no Lean and no nanoda; see ci-os, ci-silicon and ci-proofs"),
        "attest": (NOT_RUN, "no step of this workflow signs anything"),
    }

    tcb = metal_root / "tcb"
    pcbm: dict[str, dict[str, int]] = {}
    prototypes = metal_root / "experimental"
    for isa, crates in (
        ("rv64", (metal_root / "synth" / "vm-rv64-emu", tcb / "vm-isa-rv64")),
        ("aarch64", (prototypes / "vm-isa-aarch64",)),
        ("x86_64", (prototypes / "vm-isa-x86_64",)),
    ):
        # The bundle builders return `[u8; KERNEL_VMP_PCBM_SIZE]`, so the compiler enforces this size.
        dirs = tuple(crate / "src" for crate in (*crates, tcb / "vm-pcbm-format"))
        pcbm[isa] = {
            "pcbm_bytes": rust_usize_const("KERNEL_VMP_PCBM_SIZE", *dirs),
            "text_bytes": rust_usize_const("KERNEL_TEXT_SIZE", *dirs),
            "proof_bytes": rust_usize_const("KERNEL_VMP_PROOF_SIZE", *dirs),
        }
    lrat_loc = _count_loc(tcb / "stage0-lrat-check" / "src")
    noetheron_loc = _count_loc(tcb / "noetheron-core-bdag" / "src", tcb / "noetheron-ext-edag" / "src")

    metrics: dict[str, Any] = {
        "crates": crate_count,
        "stage0_tcb_verifier_sloc": stage0_tcb_sloc,
        "stage0_tcb_sloc_ceiling": 2500,
        "stage0_tcb_by_crate": stage0_tcb_by_crate,
        "rv64_pcbm_bytes": pcbm["rv64"]["pcbm_bytes"],
        "aarch64_pcbm_bytes": pcbm["aarch64"]["pcbm_bytes"],
        "x86_64_pcbm_bytes": pcbm["x86_64"]["pcbm_bytes"],
        "noetheron_tcb_loc": noetheron_loc,
    }
    cargo_results = ev.load("cargo-test")[1].get("cargo_tests", {})
    if cargo_results:
        metrics["cargo_tests_passed"] = sum(res["passed"] for res in cargo_results.values())
    if ev.passed_test("noetheron_mutant_kill_40", "kills_40_of_40_cmos0_bdag_and_edag_mutants"):
        metrics["noetheron_mutants_killed"] = 40

    def rec(key: str) -> str:
        return f"{recorded[key]['value']:,}"

    rv64_rom_label = f"{rv64_rom_bytes} B ROM" if rv64_rom_bytes is not None else "unbuilt locally"
    aarch64_rom_label = f"{aarch64_rom_bytes} B ROM" if aarch64_rom_bytes is not None else "unbuilt locally"
    x86_64_rom_label = f"{x86_64_rom_bytes} B ROM" if x86_64_rom_bytes is not None else "unbuilt locally"

    doc: dict[str, Any] = {
        "schema": SCHEMA_VERSION,
        "generated_utc": ts_utc,
        "repo": "mischa-thisness/physproof-system",
        "metal_subdir": "metal/",
        "commit_sha": commit_full,
        "commit_sha_short": commit_short,
        "commit": {
            "short": commit_short,
            "full": commit_full,
        },
        "crate_count": crate_count,
        "external_deps": count_external_deps(metal_root),
        "council_record": "CNL-20261220-BC75",
        "isas": [
            {
                "id": "rv64gc",
                "name": "RV64GC",
                "maturity_stratum": "E1",
                "isolation_mode": "hardware_pmp_qemu",
                "privilege_transition": "M-mode -> U-mode (mret / ECALL)",
                "stage0_crate": "vm-stage0",
                "isa_crate": "vm-isa-rv64",
                "target": "riscv64gc-unknown-none-elf",
                "rom_bytes": rv64_rom_bytes,
                **pcbm["rv64"],
                "isolation": "E1 · Hardware-Enforced Locked NAPOT PMP (L=1, W^X) + vm-stage0-flight 100-Step Control (QEMU virt)",
                "qemu_machine": "virt",
                "qemu_boot_tokens": list(dict.fromkeys(tok for toks in RV64_BOOTS.values() for tok in toks)),
                "status": _combine(auth, vcg, boots)[0],
            },
            {
                "id": "aarch64",
                "name": "AArch64 EL2 (Experimental E0)",
                "maturity_stratum": "E0",
                "isolation_mode": "prototype_unisolated",
                "privilege_transition": "EL2 -> EL0 (MMU-off flat UART stub)",
                "stage0_crate": "vm-stage0-aarch64",
                "isa_crate": "vm-isa-aarch64",
                "target": "aarch64-unknown-none",
                "rom_bytes": aarch64_rom_bytes,
                **pcbm["aarch64"],
                "isolation": "E0 · prototype_unisolated: EL2 -> EL0 MMU-off flat UART stub (no hardware Stage-2/DART/SMMUv3 yet)",
                "qemu_machine": "virt,virtualization=on",
                "qemu_boot_tokens": [
                    "STAGE0_AARCH64_VCG_OK",
                    "STAGE0_AARCH64_LRAT_OK",
                    "STAGE0_AARCH64_VERIFIED_BOOT",
                    "VM_AARCH64_PCBM_OK",
                    "PCBM_AARCH64_HALT_OK",
                ],
                "status": "experimental",
            },
            {
                "id": "x86_64",
                "name": "x86-64 PVH Ring-0 (Experimental E0)",
                "maturity_stratum": "E0",
                "isolation_mode": "prototype_unisolated",
                "privilege_transition": "PVH 32->64 Ring-0 -> X86_64Core software interpreter",
                "stage0_crate": "vm-stage0-x86_64",
                "isa_crate": "vm-isa-x86_64",
                "target": "x86_64-unknown-none",
                "rom_bytes": x86_64_rom_bytes,
                **pcbm["x86_64"],
                "isolation": "E0 · prototype_unisolated: Ring-0 Rust X86_64Core software interpreter over .bss GUEST_RAM (no hardware VMX/EPT/VT-d)",
                "qemu_machine": "q35",
                "qemu_boot_tokens": [
                    "STAGE0_X86_64_VCG_OK",
                    "STAGE0_X86_64_LRAT_OK",
                    "STAGE0_X86_64_VERIFIED_BOOT",
                    "VM_X86_64_PCBM_OK",
                    "PCBM_X86_64_HALT_OK",
                ],
                "status": "experimental",
            },
        ],
        "subsystems": [
            {
                "id": "lrat0-lean",
                "name": "PhysProofSoC.Lrat0 (#103) + Stage0LratValidation (#109)",
                "layer": "Pure-CIC_0 RUP LRAT Checker & 35-Insn RV64GC TV",
                "in_tcb": True,
                "status": gate_states["lean_nanoda"][0],
                "proof_surface": "Pure CIC_0 Lean 4 (0 axioms): universal RUP LRAT soundness + wire-codec fixtures + 35-insn RV64GC TV (Rust VCGs outside Lean proof)",
                "metric": "checked by the Lean workflows, not by this one",
            },
            {
                "id": "stage0-lrat-check",
                "name": "stage0-lrat-check",
                "layer": "Core Proof Checker",
                "in_tcb": True,
                "status": lrat[0],
                "proof_surface": "#![no_std] #![forbid(unsafe_code)] O(|P|) VMP1 binary RUP LRAT checker",
                "metric": f"0 heap · {lrat_loc:,} LOC · {lrat[1]}",
            },
            {
                "id": "noetheron-sidecar",
                "name": "noetheron-core-bdag + noetheron-ext-edag",
                "layer": "Plane-1 Core-BDAG & Ext-EDAG Sidecar (Path C-Zero)",
                "in_tcb": True,
                "status": noetheron[0],
                "proof_surface": "#![no_std] #![forbid(unsafe_code)] BLAKE3-256 + 13-op ConvCert + RegVM + Z^7 Dim + Stoch_QBS + ArbBall DyadicLBInt (0 floats, 0 external deps)",
                "metric": f"{noetheron_loc:,} LOC · {noetheron[1]}",
            },
            {
                "id": "rv64-stage0",
                "name": "vm-isa-rv64 + vm-stage0",
                "layer": "RV64GC Bare-Metal Monitor (E1 QEMU PMP, <2,500-SLOC PCC Core)",
                "in_tcb": True,
                "status": _combine(auth, vcg, boots)[0],
                "proof_surface": "Hardware NAPOT PMP (L=1, W^X) + Wegman-Carter F_{P61} tag check (vm-pcbm-auth, tested Rust; the key is in the image) + mret/ECALL + 100-tick flight on QEMU virt (the imperative VCG is tested, not proved)",
                "metric": f"{stage0_tcb_sloc}/2,500 SLOC TCB · {rv64_rom_label} · {pcbm['rv64']['pcbm_bytes']} B .pcbm · {_combine(auth, vcg, boots)[1]}",
            },
            {
                "id": "aarch64-stage0",
                "name": "vm-isa-aarch64 + vm-stage0-aarch64",
                "layer": "AArch64 Experimental Prototype (E0, Non-TCB)",
                "in_tcb": False,
                "status": "experimental",
                "proof_surface": "E0 MMU-off EL2->EL0 UART stub on QEMU virt (no hardware Stage-2/DART/SMMUv3; quarantined to metal/experimental/)",
                "metric": f"{aarch64_rom_label} · {pcbm['aarch64']['pcbm_bytes']} B UART .pcbm · E0",
            },
            {
                "id": "x86_64-stage0",
                "name": "vm-isa-x86_64 + vm-stage0-x86_64",
                "layer": "x86-64 Experimental Prototype (E0, Non-TCB)",
                "in_tcb": False,
                "status": "experimental",
                "proof_surface": "E0 PVH Ring-0 Rust X86_64Core software interpreter on QEMU q35 (no hardware VMX/EPT/VT-d; quarantined to metal/experimental/)",
                "metric": f"{x86_64_rom_label} · {pcbm['x86_64']['pcbm_bytes']} B .pcbm · E0",
            },
            {
                "id": "metal-smt",
                "name": "metal-smt",
                "layer": "QF_ABV + LRAT Solver (Untrusted Synth)",
                "in_tcb": False,
                "status": smt[0],
                "proof_surface": "2WL CDCL + Wallace BV + CEGAR Arrays vs Z3 5.5.0 (LRAT checks propositional refutation; AIG/arrays uncertified)",
                "metric": f"{smt[1]} · recorded {recorded['smt_fuzz_total']['date']}: {rec('smt_fuzz_total')} formulas vs Z3, {rec('smt_lrat_verified')} LRAT",
            },
            {
                "id": "trace2fsm",
                "name": "vm-trace-learn + vmt-format",
                "layer": "Trace2FSM Active L* Learner (Untrusted Synth)",
                "in_tcb": False,
                "status": trace[0],
                "proof_surface": "Active L* + Interleaved BBC over 5 QEMU qtest devices (software Stage0GuardMode latches; offline m1n1 parser)",
                "metric": f"{trace[1]} · recorded {recorded['trace2fsm_qtest_ops']['date']}: {rec('trace2fsm_qtest_ops')} qtest ops, {rec('trace2fsm_dma_completions')} DMA",
            },
            {
                "id": "wasm-cores",
                "name": "vm-edge-wasm + vm-smt-wasm + vm-trace-wasm + noetheron-wasm",
                "layer": "Edge & Browser Wasm Cores",
                "in_tcb": False,
                "status": NOT_RUN,
                "proof_surface": "#![no_std] wasm32-unknown-unknown (+simd128) zero-dep cores",
                "metric": "not built by this workflow",
            },
        ],
        "metrics": metrics,
        "recorded_metrics": recorded,
        "gates": {name: status for name, (status, _) in gate_states.items()},
        "gate_evidence": {name: reason for name, (_, reason) in gate_states.items()},
        "local_changes": source["commit"] is None or source["local_changes_sha256"] is not None,
    }

    assert_zero_pii(json.dumps(doc, sort_keys=True))
    return doc


def publish_metal_status(
    base_url: str,
    status_doc: dict[str, Any],
    token: str,
) -> dict[str, Any]:
    """Upload `metal-status.json` to PhysProof Live via `PUT /`."""
    serialized = json.dumps(status_doc, indent=2, ensure_ascii=False) + "\n"
    assert_zero_pii(serialized)
    endpoint = f"{base_url.rstrip('/')}/"
    req = urllib.request.Request(
        endpoint,
        data=serialized.encode("utf-8"),
        method="PUT",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json; charset=utf-8",
            "User-Agent": "physproof-system-metal-status/1.0",
            "X-PhysProof-File": STATUS_FILENAME,
        },
    )
    with urllib.request.urlopen(req, timeout=30) as resp:
        raw = resp.read().decode("utf-8", errors="replace")
        try:
            body: Any = json.loads(raw) if raw.strip() else {}
        except json.JSONDecodeError:
            body = {"raw": raw}
        return {"ok": 200 <= resp.status < 300, "status": resp.status, "response": body}


def run_self_test() -> None:
    """Checks that hold for every generated file; `test_metal_status.py` tests the states."""
    doc = build_metal_status(generated_utc="2026-12-17T22:00:00Z")
    assert doc["schema"] == SCHEMA_VERSION
    assert doc["external_deps"] == 0
    assert doc["crate_count"] >= 15, doc["crate_count"]
    assert re.fullmatch(r"[0-9a-f]{40}", doc["commit_sha"])
    assert doc["commit"] == {"short": doc["commit_sha_short"], "full": doc["commit_sha"]}
    assert 0 < doc["metrics"]["stage0_tcb_verifier_sloc"] < doc["metrics"]["stage0_tcb_sloc_ceiling"], doc["metrics"]

    isas = {isa["id"]: isa for isa in doc["isas"]}
    assert list(isas) == ["rv64gc", "aarch64", "x86_64"], list(isas)
    for isa in doc["isas"]:
        assert isa["isolation_mode"] in ALLOWED_ISOLATION_MODES, isa["isolation_mode"]
        assert isa["rom_bytes"] is None or isa["rom_bytes"] > 0
        assert isa["pcbm_bytes"] > isa["text_bytes"] + isa["proof_bytes"] > 0
    assert (isas["rv64gc"]["maturity_stratum"], isas["rv64gc"]["isolation_mode"]) == ("E1", "hardware_pmp_qemu")
    for prototype in ("aarch64", "x86_64"):
        assert isas[prototype]["maturity_stratum"] == "E0"
        assert isas[prototype]["isolation_mode"] == "prototype_unisolated"
        assert isas[prototype]["status"] == "experimental"
    for forbidden_claim in ("VTTBR_EL2 Stage-2 Firewall", "PVH 32->64 Ring-0 -> VMX/EPT+VT-d", "4KB EPT W^X + Locked VT-d SLPT"):
        assert forbidden_claim not in json.dumps(doc), f"Refuted claim leaked: {forbidden_claim}"

    assert {s["status"] for s in doc["subsystems"]} <= {PASS, FAIL, NOT_RUN, "experimental"}
    assert set(doc["gates"].values()) <= {PASS, FAIL, NOT_RUN}
    assert doc["gates"].keys() == doc["gate_evidence"].keys()
    assert not doc["metrics"].keys() & doc["recorded_metrics"].keys()

    for sample in (
        "leaked C:\\Users\\Alice\\code",
        "leaked /Users/alice/code",
        "leaked /home/alice/code",
        "leaked alice@example.com",
        "leaked 100.64.12.34",
        "leaked 192.168.1.42",
    ):
        try:
            assert_zero_pii(sample)
            raise AssertionError(f"Expected Zero-PII guard to reject {sample!r}")
        except ValueError:
            pass

    print(
        f"build_metal_status.py self-test: PASS (schema={SCHEMA_VERSION}, crates={doc['crate_count']}, "
        f"isas={len(isas)}, subsystems={len(doc['subsystems'])}, zero-PII verified)"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Generate and optionally publish Verified Metal metal-status.json"
    )
    ap.add_argument("--out", help="Optional output file path for generated metal-status.json")
    ap.add_argument(
        "--url",
        default=os.environ.get("PHYSPROOF_SYNC_URL", DEFAULT_PUBLISH_URL),
        help=f"Target PhysProof Live base URL (default: {DEFAULT_PUBLISH_URL})",
    )
    ap.add_argument(
        "--publish",
        action="store_true",
        help="Upload metal-status.json via PUT / with X-PhysProof-File: metal-status.json",
    )
    ap.add_argument("--dry-run", action="store_true", help="Print JSON payload without uploading")
    ap.add_argument("--self-test", action="store_true", help="Run schema and zero-PII self-tests")
    ap.add_argument(
        "--evidence",
        type=pathlib.Path,
        default=record_evidence.EVIDENCE_DIR,
        help="Directory with the result files of record_evidence.py and qemu_boots.py",
    )
    args = ap.parse_args(argv)

    if args.self_test:
        run_self_test()
        return 0

    doc = build_metal_status(evidence_dir=args.evidence)
    rendered = json.dumps(doc, indent=2, ensure_ascii=False) + "\n"
    assert_zero_pii(rendered)

    if args.out:
        out_path = pathlib.Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")

    for gate, status in doc["gates"].items():
        print(f"  {gate:<11} {status:<8} {doc['gate_evidence'][gate]}", file=sys.stderr)

    if args.publish and not args.dry_run:
        if doc["local_changes"]:
            print("ERROR: refusing to publish: metal/ has uncommitted changes", file=sys.stderr)
            return 1
        token = _resolve_sync_token()
        result = publish_metal_status(args.url, doc, token)
        print(json.dumps(result, indent=2))
        return 0 if result["ok"] else 1

    if not args.out or args.dry_run:
        sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
