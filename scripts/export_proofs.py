#!/usr/bin/env python3
"""Reproducible lean4export 3.1.0 + nanoda_lib 0.4.33 proof closure exporter & R2 publisher.

Exports all 27 PhysProof System (isa/ + os/ + silicon/ + integration/) headline theorem proof closures via
Lean v4.36.0's built-in `leanexport` (`lean4export 3.1.0` NDJSON format), independently
typechecks EVERY single closure with upstream `nanoda_lib 0.4.33` (`scripts/nanoda-verify`),
compresses deterministically (`mtime=0`, gzip level 9), writes `system-proofs.json` and
`SHA256SUMS.txt`, and optionally publishes verified closures + merged 30-proof `proofs/manifest.json`
directly to `physproof.thisness.us` R2.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import time
import urllib.request
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_ENDPOINT = "https://physproof.thisness.us"
USER_AGENT = "physproof-system-export/0.5"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Canonical 27 hardware/OS/ISA/integration proof closures matching physproof-live/public/data/proofs.json.
SYSTEM_PROOFS: list[dict[str, str]] = [
    # --- Layer 4: PhysProofOS (12 proofs) + Layer 3: PhysProofISA (3 proofs) ---
    {
        "key": "leanos_stage3_sv39_opt",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 3",
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "decl": "PhysProofOS.Stage3Sv39Ipc.stage3_superopt_boots_ok",
        "summary": "193-insn superopt Stage-3 RV64GC ROM: live 3-level Sv39 (23 walks, ASID 1->2), 7-entry locked PMP, RV64M F_{2^61-1} Wegman-Carter IPC MAC + 1-bit tamper reject + Page Fault (mcause=13) + Vault PMP trap (mcause=5) -> IPC_MAC_REJ_MMU_OK.",
    },
    {
        "key": "leanos_stage3_vault_pmp",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 3",
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "decl": "PhysProofOS.Stage3Sv39Ipc.stage3_booted_pmp_blocks_adversarial_vault_pte",
        "summary": "Stage-3 Defense-in-Depth: even with a live adversarial Domain-B Sv39 PTE mapping VA 0x1000 -> PA 0x8000_1000, hardware-locked PMP1 blocks Vault exfiltration (mcause=5) while cross-domain VA 0x3000 traps Sv39 (mcause=13).",
    },
    {
        "key": "leanos_p61_rv64_mac",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 3 Crypto",
        "module": "PhysProofOS.P61Rv64Mac",
        "decl": "PhysProofOS.P61Rv64Mac.wcMac61Routine_universal_unique_key",
        "summary": "Constant-time branchless RV64M F_{2^61-1} Wegman-Carter MAC (21 insns / 84 B): exact 1/(2^61-1) forgery bound & unconditional 1-bit tamper rejection lifted directly onto bare-metal RV64GC machine words.",
    },
    {
        "key": "leanos_rustc_validation",
        "pkg": "os",
        "tier": "PhysProof OS · Compiler TCB",
        "module": "PhysProofOS.RustcValidation",
        "decl": "PhysProofOS.RustcValidation.rustc_stage1_contract_end_to_end",
        "summary": "Closing the TCB: 10/10 real rustc 1.100.0 (riscv64gc-unknown-none-elf) compiled firmware functions (90 insns / 360 B, 0 relocs) universally translation-validated in Lean 4.",
    },
    {
        "key": "leanos_rustc_crypto",
        "pkg": "os",
        "tier": "PhysProof OS · Compiler TCB",
        "module": "PhysProofOS.RustcCryptoValidation",
        "decl": "PhysProofOS.RustcCryptoValidation.rustc_crypto_bundle_valid",
        "summary": "Closing the Crypto Compiler TCB: live rustc 1.100.0 RV64GC rv64_vault_otp_seal_byte (2 insns) + rv64_wc_mac_block (48 insns, 0 branches/div/mem) universally translation-validated against PhysProofISA.ItsCrypto.",
    },
    {
        "key": "leanos_const_time",
        "pkg": "os",
        "tier": "PhysProof OS · Constant-Time",
        "module": "PhysProofOS.ConstTime",
        "decl": "PhysProofOS.ConstTime.checkBlockCt_trace_sound",
        "summary": "Architectural constant-time taint verifier over PhysProofISA.Stage3Isa: secret-independent control flow, memory addresses, div/rem operands, and indirect jumps across straight-line and public-bound loops.",
    },
    {
        "key": "leanos_superopt_equiv",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptEquiv",
        "decl": "PhysProofOS.SuperoptEquiv.superopt_ct_headline_bundle",
        "summary": "Universal RV64GC superopt & CT bundle: 12->6 branchless Sv39 PTE leaf (-50% size, CT upgrade over rustc 1.100.0), CT certification of OTP/wc_mac_block/Horner loop, and 4/4 kernel-rejected mutants.",
    },
    {
        "key": "leanos_microkernel_opt",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 2",
        "module": "PhysProofOS.Microkernel",
        "decl": "PhysProofOS.Microkernel.microkernel_superopt_boots_ok",
        "summary": "72-insn superopt RV64GC ECALL microkernel ROM: SYS_OTP_SEAL + zeroize + 3x SYS_UART_PUTC + 5/5 scrubs + Vault trap -> SYS_OK.",
    },
    {
        "key": "leanos_roundtrip_ni",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 2",
        "module": "PhysProofOS.Microkernel",
        "decl": "PhysProofOS.Microkernel.roundtrip_ecall_noninterference",
        "summary": "P=NP-invariant round-trip U -> ecall -> M -> mret -> U information-theoretic noninterference over arbitrary U-mode programs.",
    },
    {
        "key": "leanos_sv39_pmp",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 2B",
        "module": "PhysProofOS.SecurityProof",
        "decl": "PhysProofOS.SecurityProof.sv39_vault_unmapped_pmp_layered",
        "summary": "Defense-in-depth: hardware-locked PMP blocks Secret Vault & M-ROM even under arbitrary adversarial S-mode Sv39 page tables.",
    },
    {
        "key": "leanos_wc_poly_bound",
        "pkg": "isa",
        "tier": "PhysProof ISA · ITS Crypto",
        "module": "PhysProofISA.ItsCrypto",
        "decl": "PhysProofISA.ItsCrypto.wcPolyMac61_forgery_keys_le",
        "summary": "Multi-block Wegman-Carter polynomial MAC forgery bound over prime field F_{2^61-1} (<= d/(2^61-1) unconditionally).",
    },
    {
        "key": "leanos_p61_prime",
        "pkg": "isa",
        "tier": "PhysProof ISA · ITS Crypto",
        "module": "PhysProofISA.ItsCrypto",
        "decl": "PhysProofISA.ItsCrypto.p61_prime",
        "summary": "Self-contained zero-Mathlib kernel Pocklington primality certificate for Mersenne prime P61 = 2^61 - 1.",
    },
    {
        "key": "leanos_wc_mac61",
        "pkg": "isa",
        "tier": "PhysProof ISA · ITS Crypto",
        "module": "PhysProofISA.ItsCrypto",
        "decl": "PhysProofISA.ItsCrypto.wcMac61_universal_unique_key",
        "summary": "Wegman-Carter strongly universal_2 unique-key theorem over F_{2^61-1} (exact 1/(2^61-1) forgery bound).",
    },
    {
        "key": "leanos_noninterference",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 1",
        "module": "PhysProofOS.SecurityProof",
        "decl": "PhysProofOS.SecurityProof.umode_secret_noninterference",
        "summary": "P=NP & P=BQP invariant hardware-enforced noninterference across arbitrary U-mode programs and step counts.",
    },
    {
        "key": "leanos_isolation_opt",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 1",
        "module": "PhysProofOS.BootProof",
        "decl": "PhysProofOS.BootProof.isolation_superopt_traps_and_boots_ok",
        "summary": "44-insn superopt Stage-1 locked-PMP ROM (-24.1% size, -23.7% cyc) trapping U-mode vault exfiltration -> PMP_OK.",
    },
    # --- Layers 1-2: PhysProofSoC (11 proofs, zero OS dependency) ---
    {
        "key": "soc_vault_gate",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.1",
        "module": "PhysProofSoC.RtlIr",
        "decl": "PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode",
        "summary": "Hardware Vault Gate AST: CE, WE, rdata_bus, and zeroize strobe are identically 0 in non-M mode.",
    },
    {
        "key": "soc_pmp_lock",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.1",
        "module": "PhysProofSoC.RtlIr",
        "decl": "PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable",
        "summary": "Hardware PMP L=1 lock byte AST unconditionally retains configuration until hardware reset.",
    },
    {
        "key": "soc_mac61_eq",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.1",
        "module": "PhysProofSoC.Mac61Tile",
        "decl": "PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61",
        "summary": "Constant-time hardware Mersenne-61 MAC datapath equals PhysProofISA.ItsCrypto.wcMac61 over F_{2^61-1}.",
    },
    {
        "key": "soc_landauer_zeroize",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.1",
        "module": "PhysProofSoC.LandauerTile",
        "decl": "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact",
        "summary": "1-cycle hardware Vault zeroize erases exactly popcount(secret) bits (exact Landauer erasure witness).",
    },
    {
        "key": "soc_cycle_ni",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RefinementProof",
        "decl": "PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference",
        "summary": "Cycle-accurate wire-level noninterference under live 3-level Sv39 + 8-entry PMP + custom-0: U-mode binaries leak 0 bits of the 4 KB Secret Vault across all cycles, UART, mmuWalks, and Landauer CSRs.",
    },
    {
        "key": "soc_inst_refines",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RefinementProof",
        "decl": "PhysProofSoC.RefinementProof.rtl_inst_refines_stepSecure",
        "summary": "Backward-compatible 4-phase synchronous Stage-3 RTL FSM refines Stage-1/2 PhysProofISA.Rv64.stepSecure identically when satp=Bare and PMP4..7 are off.",
    },
    {
        "key": "soc_custom0_dec",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RtlIr",
        "decl": "PhysProofSoC.RtlIr.ir_custom0_zeroize_traps_non_mmode",
        "summary": "Verified custom-0 (0x0B) hardware decoder AST (pp_custom0_dec): pp.zeroize strobe is identically 0 and traps mcause=2 in U-mode and S-mode.",
    },
    {
        "key": "soc_stage3_refines",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RefinementProof",
        "decl": "PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3",
        "summary": "4-phase synchronous RTL FSM (fetch->decode->exec->wb) refines PhysProofISA.Stage3Isa.stepStage3 (RV64IMW + Zicsr + S-mode/Sv39 + 8-entry PMP) identically.",
    },
    {
        "key": "soc_sv39_vault_sep",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RefinementProof",
        "decl": "PhysProofSoC.RefinementProof.rtl_sv39_separates_page_fault_from_vault_pmp_fault",
        "summary": "Live 3-level Sv39 PTW separates unmapped Page Faults (mcause=13) from physical Vault PMP1 Access Fault (mcause=5, vault_ce=0, vault_rdata_bus=0 across all 4 cycles) over any pmp6-resident page table.",
    },
    {
        "key": "soc_custom0_mac61",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RefinementProof",
        "decl": "PhysProofSoC.RefinementProof.rtl_custom0_mac61_eq_wcMac61",
        "summary": "Verified custom-0 pp.mac61 instruction executes constant-time F_{2^61-1} Wegman-Carter MAC identically to PhysProofISA.ItsCrypto.wcMac61 in 1 instruction.",
    },
    {
        "key": "soc_custom0_zeroize_trap",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL v0.2",
        "module": "PhysProofSoC.RefinementProof",
        "decl": "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode",
        "summary": "Verified custom-0 pp.zeroize instruction unconditionally traps Illegal Instruction (mcause=2) with vault_zeroize_en=0 and unchanged Vault memory in U/S-mode.",
    },
    # --- Layer 5: PhysProofSystem Integration (1 proof) ---
    {
        "key": "system_custom0_lowering",
        "pkg": "integration",
        "tier": "PhysProof System · Integration",
        "module": "PhysProofSystem.Custom0Lowering",
        "decl": "PhysProofSystem.Custom0Lowering.custom0_mac61_lowers_rustc_wc_mac_block",
        "summary": "Cross-layer custom-0 lowering theorem: 1-instruction silicon pp.mac61 (4 B) universally refines 48-instruction rustc 1.100.0 RV64GC rv64_wc_mac_block (192 B, 48x compression) over F_{2^61-1}.",
    },
]

# Fallback static Layer-6 PhysProof entries if live /proofs.json is unreachable.
DEFAULT_PHYSPROOF_ENTRIES: list[dict[str, Any]] = [
    {
        "key": "grid_exists_flip",
        "tier": "PhysProof · Tier 1 (<1s)",
        "module": "PhysProof.Targets.GridIsoperimetry.Core",
        "decl": "PhysProof.GridAreaLaw.exists_flip",
        "summary": "Discrete intermediate-value theorem on open grids underlying area-law boundary entropy bounds.",
        "url": "/proof-grid_exists_flip.ndjson.gz",
        "gz_bytes": 735462,
        "raw_bytes": 4598142,
    },
    {
        "key": "it_from_bit_gap",
        "tier": "PhysProof · Tier 2",
        "module": "PhysProof.Foundations.ItFromBit.GapCorrectness",
        "decl": "PhysProof.gapDetectorDirect_eq_hasGap",
        "summary": "Wheeler It-from-Bit gap detector soundness & equivalence theorem.",
        "url": "/proof-it_from_bit_gap.ndjson.gz",
        "gz_bytes": 864469,
        "raw_bytes": 5391067,
    },
    {
        "key": "digital_bootstrap",
        "tier": "PhysProof · Tier 2",
        "module": "PhysProof.Targets.DigitalPhysicsBootstrap",
        "decl": "PhysProof.kernel_simulable_by_bf",
        "summary": "Digital Physics Bootstrap: kernel dynamics simulated cleanly by a minimal BF automaton.",
        "url": "/proof-digital_bootstrap.ndjson.gz",
        "gz_bytes": 908880,
        "raw_bytes": 5703385,
    },
]


def find_bin(name: str, extra_dirs: list[pathlib.Path] | None = None) -> str:
    found = shutil.which(name)
    if found:
        return found
    for d in extra_dirs or []:
        cand = d / (f"{name}.exe" if os.name == "nt" else name)
        if cand.is_file():
            return str(cand)
    raise FileNotFoundError(f"Required binary `{name}` not found in PATH")


def ensure_nanoda_verify(cargo: str) -> pathlib.Path:
    crate_dir = REPO_ROOT / "scripts" / "nanoda-verify"
    bin_name = "nanoda-verify.exe" if os.name == "nt" else "nanoda-verify"
    bin_path = crate_dir / "target" / "release" / bin_name
    if not bin_path.is_file():
        print("[nanoda-verify] Building native nanoda_lib 0.4.33 verifier...", flush=True)
        res = subprocess.run(
            [cargo, "build", "--release"],
            cwd=str(crate_dir),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if res.returncode != 0:
            sys.stderr.write(res.stdout)
            raise RuntimeError("Failed to build scripts/nanoda-verify")
    return bin_path


def resolve_leanexport(lake: str, pkg_dir: pathlib.Path) -> str:
    res = subprocess.run(
        [lake, "env", "printenv", "LEAN_SYSROOT"],
        cwd=str(pkg_dir),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if res.returncode == 0 and res.stdout.strip():
        sysroot = pathlib.Path(res.stdout.strip())
        cand = sysroot / "bin" / ("leanexport.exe" if os.name == "nt" else "leanexport")
        if cand.is_file():
            return str(cand)
    # Fallback via lean --print-prefix
    res2 = subprocess.run(
        [lake, "env", "lean", "--print-prefix"],
        cwd=str(pkg_dir),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if res2.returncode == 0 and res2.stdout.strip():
        cand = pathlib.Path(res2.stdout.strip()) / "bin" / ("leanexport.exe" if os.name == "nt" else "leanexport")
        if cand.is_file():
            return str(cand)
    return "leanexport"


def deterministic_gzip(raw: bytes) -> bytes:
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=9, mtime=0) as gz:
        gz.write(raw)
    return buf.getvalue()


def put_r2(endpoint: str, token: str, target_file: str, data: bytes, content_type: str) -> None:
    req = urllib.request.Request(
        f"{endpoint.rstrip('/')}/",
        data=data,
        method="PUT",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": content_type,
            "X-PhysProof-File": target_file,
            "User-Agent": USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=60) as resp:
        body = resp.read().decode("utf-8", errors="replace")
        print(f"  [R2 PUT] {target_file} ({len(data)} B) -> {resp.status} {body}", flush=True)


def load_base_physproof_entries(merge_manifest: pathlib.Path | None, endpoint: str) -> list[dict[str, Any]]:
    if merge_manifest and merge_manifest.is_file():
        doc = json.loads(merge_manifest.read_text(encoding="utf-8"))
        entries = [p for p in doc.get("proofs", []) if not p["key"].startswith(("leanos_", "soc_", "system_"))]
        if entries:
            return entries
    try:
        req = urllib.request.Request(
            f"{endpoint.rstrip('/')}/proofs.json?nocache=1",
            headers={"User-Agent": USER_AGENT},
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            doc = json.loads(resp.read().decode("utf-8"))
        entries = [p for p in doc.get("proofs", []) if not p["key"].startswith(("leanos_", "soc_", "system_"))]
        if entries:
            return entries
    except Exception as exc:
        print(f"[warn] Could not fetch live /proofs.json ({exc}); using fallback PhysProof entries", file=sys.stderr)
    return list(DEFAULT_PHYSPROOF_ENTRIES)


def main() -> int:
    ap = argparse.ArgumentParser(description="Export & nanoda_lib-verify all 27 physproof-system proof closures")
    ap.add_argument("--out-dir", type=pathlib.Path, default=REPO_ROOT / "build" / "proofs")
    ap.add_argument("--keys", type=str, default="", help="Optional comma-separated subset of proof keys")
    ap.add_argument("--skip-build", action="store_true", help="Skip `lake build` before exporting")
    ap.add_argument("--merge-manifest", type=pathlib.Path, default=None, help="Existing proofs.json to merge with (writes merged proofs.json to --out-dir and updates --write-manifest if set)")
    ap.add_argument("--write-manifest", type=pathlib.Path, default=None, help="Optional path to write merged 30-proof proofs.json (e.g. ../physproof-live/public/data/proofs.json)")
    ap.add_argument("--publish", action="store_true", help="PUT all verified closures + merged proofs/manifest.json to R2")
    ap.add_argument("--endpoint", default=os.environ.get("PHYSPROOF_SYNC_URL", DEFAULT_ENDPOINT))
    args = ap.parse_args()

    lake = find_bin("lake", [pathlib.Path.home() / ".elan" / "bin"])
    cargo_extra = [pathlib.Path.home() / ".cargo" / "bin"]
    if os.environ.get("CARGO_HOME"):
        cargo_extra.insert(0, pathlib.Path(os.environ["CARGO_HOME"]) / "bin")
    cargo = find_bin("cargo", cargo_extra)

    selected = SYSTEM_PROOFS
    if args.keys.strip():
        want = {k.strip() for k in args.keys.split(",") if k.strip()}
        selected = [p for p in SYSTEM_PROOFS if p["key"] in want]
        if len(selected) != len(want):
            missing = sorted(want - {p["key"] for p in selected})
            raise SystemExit(f"Unknown proof key(s): {missing}")

    if not args.skip_build:
        for pkg in ("isa", "os", "silicon", "integration"):
            print(f"[build] lake build in {pkg}/ ...", flush=True)
            res = subprocess.run([lake, "build"], cwd=str(REPO_ROOT / pkg))
            if res.returncode != 0:
                return res.returncode

    nanoda_bin = ensure_nanoda_verify(cargo)
    leanexport_bin = resolve_leanexport(lake, REPO_ROOT / "isa")
    print(f"[export] Using leanexport={leanexport_bin} and nanoda_verify={nanoda_bin}", flush=True)

    args.out_dir.mkdir(parents=True, exist_ok=True)
    exported_entries: list[dict[str, Any]] = []
    checksums: list[str] = []
    t_all = time.monotonic()

    for idx, spec in enumerate(selected, start=1):
        pkg_dir = REPO_ROOT / spec["pkg"]
        key = spec["key"]
        mod = spec["module"]
        decl = spec["decl"]
        t0 = time.monotonic()
        proc = subprocess.run(
            [lake, "env", leanexport_bin, mod, "--", decl],
            cwd=str(pkg_dir),
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        if proc.returncode != 0:
            sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
            raise RuntimeError(f"leanexport failed for {key} ({mod} -- {decl})")

        raw = proc.stdout
        if not raw.startswith(b'{"meta":'):
            raise RuntimeError(f"Unexpected leanexport output header for {key}: {raw[:120]!r}")
        first_line = json.loads(raw.split(b"\n", 1)[0].decode("utf-8"))
        fmt_ver = first_line.get("meta", {}).get("format", {}).get("version", "")
        if fmt_ver != "3.1.0":
            raise RuntimeError(f"Expected lean4export format 3.1.0, got {fmt_ver!r} for {key}")

        gz = deterministic_gzip(raw)
        out_gz = args.out_dir / f"{key}.ndjson.gz"
        out_gz.write_bytes(gz)

        vproc = subprocess.run(
            [str(nanoda_bin), "--input", str(out_gz), "--target", decl],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if vproc.returncode != 0:
            sys.stderr.write(vproc.stdout + "\n" + vproc.stderr + "\n")
            raise RuntimeError(f"nanoda_lib 0.4.33 REJECTED {key} ({decl})")
        vrep = json.loads(vproc.stdout.strip())
        if not (vrep.get("ok") and vrep.get("target_found") and vrep.get("target_is_proof") and vrep.get("standard_axioms_only")):
            raise RuntimeError(f"nanoda_lib 0.4.33 audit failed for {key}: {vrep}")
        bad_ax = [a for a in vrep.get("axioms", []) if a not in ALLOWED_AXIOMS]
        if bad_ax:
            raise RuntimeError(f"Disallowed axioms in {key}: {bad_ax}")

        sha = hashlib.sha256(gz).hexdigest()
        checksums.append(f"{sha}  {key}.ndjson.gz")
        dt = round(time.monotonic() - t0, 2)
        print(
            f"  [{idx:02d}/{len(selected):02d}] VERIFIED {key} ({decl}): "
            f"{vrep['decls_checked']} decls, axioms={vrep['axioms']}, "
            f"{len(gz):,} B gz / {len(raw):,} B raw ({dt}s)",
            flush=True,
        )
        exported_entries.append(
            {
                "key": key,
                "tier": spec["tier"],
                "module": mod,
                "decl": decl,
                "summary": spec["summary"],
                "url": f"/proof-{key}.ndjson.gz",
                "gz_bytes": len(gz),
                "raw_bytes": len(raw),
            }
        )

    toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("leanprover/lean4:", "")
    sys_manifest = {
        "schema": "ppl-system-proofs-v1",
        "engine": "nanoda_lib 0.4.33 (native)",
        "exporter": f"lean4export 3.1.0 (Lean {toolchain})",
        "proof_count": len(exported_entries),
        "proofs": exported_entries,
    }
    (args.out_dir / "system-proofs.json").write_text(json.dumps(sys_manifest, indent=2) + "\n", encoding="utf-8")
    (args.out_dir / "SHA256SUMS.txt").write_text("\n".join(checksums) + "\n", encoding="utf-8")

    # Build merged 30-proof manifest when all 27 closures were exported.
    merged_manifest: dict[str, Any] | None = None
    if len(exported_entries) == len(SYSTEM_PROOFS):
        base_entries = load_base_physproof_entries(args.merge_manifest, args.endpoint)
        merged_manifest = {
            "schema": "ppl-proofs-v1",
            "engine": "nanoda_lib 0.4.33 (wasm32)",
            "exporter": f"lean4export 3.1.0 (Lean {toolchain})",
            "proofs": base_entries + exported_entries,
        }
        merged_txt = json.dumps(merged_manifest, indent=2) + "\n"
        (args.out_dir / "proofs.json").write_text(merged_txt, encoding="utf-8")
        if args.write_manifest:
            args.write_manifest.write_text(merged_txt, encoding="utf-8")
            print(f"[manifest] Updated {args.write_manifest} ({len(merged_manifest['proofs'])} total proofs)", flush=True)

    print(f"[DONE] Exported & verified {len(exported_entries)}/{len(selected)} closures in {round(time.monotonic() - t_all, 1)}s", flush=True)

    if args.publish:
        token = (os.environ.get("PHYSPROOF_SYNC_TOKEN") or os.environ.get("SYNC_TOKEN") or "").strip()
        if not token:
            raise SystemExit("ERROR: --publish requires PHYSPROOF_SYNC_TOKEN")
        if merged_manifest is None:
            raise SystemExit(f"ERROR: --publish requires exporting all {len(SYSTEM_PROOFS)} system proofs")
        for entry in exported_entries:
            key = entry["key"]
            gz_bytes = (args.out_dir / f"{key}.ndjson.gz").read_bytes()
            put_r2(args.endpoint, token, f"proofs/{key}.ndjson.gz", gz_bytes, "application/gzip")
        put_r2(
            args.endpoint,
            token,
            "proofs/manifest.json",
            (args.out_dir / "proofs.json").read_bytes(),
            "application/json; charset=utf-8",
        )
        print(f"[PUBLISH] All {len(SYSTEM_PROOFS)} proof closures + {len(merged_manifest['proofs'])}-proof proofs/manifest.json synced to R2.", flush=True)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
