#!/usr/bin/env python3
"""Reproducible lean4export 3.1.0 + nanoda_lib 0.4.33 proof closure exporter & R2 publisher.

Exports all 41 PhysProof System (isa/ + os/ + silicon/ incl. 6 pure-CIC_0 cmos0_* + integration/) headline theorem proof closures via
Lean v4.37.0's built-in `leanexport` (`lean4export 3.1.0` NDJSON format), independently
typechecks EVERY single closure with upstream `nanoda_lib 0.4.33` (`scripts/nanoda-verify` + 1T `kernel.wasm`),
compresses deterministically (`mtime=0`, gzip level 9), checks that no closure redefines the arithmetic which
the kernel computes natively (`arithmetic_gate.py`), writes `system-proofs.json` and `SHA256SUMS.txt`, and
optionally publishes verified closures + merged `proofs/manifest.json`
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
from concurrent.futures import ThreadPoolExecutor
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
DEFAULT_ENDPOINT = "https://physproof.thisness.us"
USER_AGENT = "physproof-system-export/0.6"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SUPPORTED_TIERS = frozenset({"kernel_pure", "zero_axiom"})
DEFAULT_TIER = "kernel_pure"


def resolve_entry_tier(spec: dict[str, Any] | None = None, cli_tier: str = DEFAULT_TIER) -> str:
    """Resolve verification trust tier from CLI `--tier` and optional per-entry config."""
    if cli_tier not in SUPPORTED_TIERS:
        raise ValueError(f"Unsupported tier {cli_tier!r} (expected one of {sorted(SUPPORTED_TIERS)})")
    if cli_tier == "zero_axiom":
        return "zero_axiom"
    if spec is not None:
        audit_tier = spec.get("audit_tier")
        if audit_tier is not None:
            if audit_tier not in SUPPORTED_TIERS:
                raise ValueError(
                    f"Unsupported per-entry audit_tier {audit_tier!r} "
                    f"(expected one of {sorted(SUPPORTED_TIERS)})"
                )
            return str(audit_tier)
        if spec.get("tier") == "zero_axiom":
            return "zero_axiom"
    return "kernel_pure"


def _count_or_list_nonempty(val: Any) -> bool:
    if isinstance(val, int):
        return val > 0
    if isinstance(val, (list, tuple, set, frozenset, dict)):
        return len(val) > 0
    return bool(val)


def validate_verify_report_for_tier(
    rep: dict[str, Any],
    key: str,
    tier: str = DEFAULT_TIER,
    *,
    sig_res: dict[str, Any] | None = None,
    engine_label: str = "nanoda_lib 0.4.33",
) -> list[str]:
    """Validate a native/wasm verifier JSON report against the 6-conjunct CIC_0 or kernel_pure policy."""
    if tier not in SUPPORTED_TIERS:
        raise ValueError(f"Unsupported tier {tier!r} (expected one of {sorted(SUPPORTED_TIERS)})")
    errors: list[str] = []
    if not rep.get("ok"):
        errors.append(f"{engine_label} ok=False for {key}: {rep.get('error')}")
    if not rep.get("target_found"):
        errors.append(f"{engine_label} target_found=False for {key}")
    if not rep.get("target_is_proof"):
        errors.append(f"{engine_label} target_is_proof=False for {key}")

    axioms = list(rep.get("axioms", []))
    if tier == "zero_axiom":
        if axioms:
            errors.append(f"{engine_label} zero_axiom forbids axioms in {key}: {axioms}")
        if "quots" in rep and _count_or_list_nonempty(rep["quots"]):
            errors.append(f"{engine_label} zero_axiom forbids quots in {key}: {rep['quots']}")
        if "opaques" in rep and _count_or_list_nonempty(rep["opaques"]):
            errors.append(f"{engine_label} zero_axiom forbids opaques in {key}: {rep['opaques']}")
        if sig_res is not None:
            if not sig_res.get("target_is_proof"):
                errors.append(f"Layer 1 zero_axiom target_is_proof=False for {key}")
            if sig_res.get("axioms"):
                errors.append(f"Layer 1 zero_axiom forbids axioms in {key}: {sig_res['axioms']}")
            if sig_res.get("quots"):
                errors.append(f"Layer 1 zero_axiom forbids quots in {key}: {sig_res['quots']}")
            if sig_res.get("opaques"):
                errors.append(f"Layer 1 zero_axiom forbids opaques in {key}: {sig_res['opaques']}")
    else:
        if not rep.get("standard_axioms_only"):
            errors.append(f"{engine_label} standard_axioms_only=False for {key}: {axioms}")
        bad_ax = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if bad_ax:
            errors.append(f"{engine_label} disallowed axioms in {key}: {bad_ax}")
    return errors

# Council-approved single-threaded browser `kernel.wasm` (`nanoda_lib 0.4.33`) 3-axis gate:
#   1. Raw NDJSON size <= 25 MiB (emit warning above 22 MiB)
#   2. Peak 1T Wasm linear memory <= 256 MB
#   3. Single-threaded Wasm verification latency <= 5,000 ms
RAW_WARN_BYTES = 22 * 1024 * 1024       # 22 MiB (23,068,672 B)
RAW_MAX_BYTES = 25 * 1024 * 1024        # 25 MiB (26,214,400 B)
WASM_RAM_MAX_BYTES = 256 * 1000 * 1000  # 256 MB (strictly < 256 MiB as well)
WASM_TIME_MAX_MS = 5000.0               # 5,000 ms single-threaded Wasm verify budget

# A busy machine can double the wall-clock time of the same closure, so a time above the limit is
# measured again, and the fastest of these runs counts.
WASM_TIME_SAMPLES = 3

# All 4 pre-Phase-1 legacy closures (Stage-2/3 boots + soc_cycle_ni) have been refactored to
# pass the strict 25 MiB / 256 MB / 5,000 ms single-threaded browser Wasm gate with zero pins.
LEGACY_WASM_CEILINGS: dict[str, dict[str, Any]] = {}

WASM_ISA_FEATURES = "+simd128,+bulk-memory,+nontrapping-fptoint,+sign-ext"

# Canonical 44 hardware/OS/ISA/integration proof closures matching physproof-live/public/data/proofs.json
# in deterministic canonical order: [6 pure-CIC_0 cmos0_*] + [3 pure-CIC_0 PP-0260 neural/wire] + [35 kernel_pure ISA/OS/SoC/Integration].
SYSTEM_PROOFS: list[dict[str, Any]] = [
    # --- Layers 1-2: Tier-0 Pure CIC_0 CMOS Silicon Spine (6 proofs, 0 axioms / 0 Quot / 0 opaque) ---
    {
        "key": "cmos0_vault_gate",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.Cmos0",
        "decl": "PhysProofSoC.Cmos0.cmos0_vault_gate_blocks_non_mmode",
        "summary": "Tier-0 Pure CIC_0 (0 axioms, 0 quots, 0 opaques) 64-bit CMOS transistor-level lowering of SOC-001 pp_vault_gate: non-M mode drives CE=WE=zeroize=0 and all 64 read-data wires to Low0 across the SKY130 4-valued switch lattice (77 decls, 23.3 KiB gz, 22.9 ms Wasm — 67x smaller than BitVec).",
    },
    {
        "key": "cmos0_pmp_lock_byte",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.Cmos0",
        "decl": "PhysProofSoC.Cmos0.cmos0_pmp_lock_byte_immutable",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) 8-bit dual-phase master-slave CMOS DFF lowering of SOC-002 pp_pmp_lock_byte: locked PMP configuration byte remains immutable under non-overlapping SKY130 clock timing (95 decls, 28.5 KiB gz, 26.7 ms Wasm).",
    },
    {
        "key": "cmos0_buridan_no_go",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.Cmos0",
        "decl": "PhysProofSoC.Cmos0.buridan_metastable_no_go",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) constructive Buridan Metastability No-Go Theorem: arbitrary-depth finite acyclic CMOS GateNets (INV/NAND2/NOR2/MUX2) fed forbidden-band MetaX inputs can never forge deterministic Low0 or High1 (68 decls, 23.5 KiB gz, 24.6 ms Wasm).",
    },
    {
        "key": "cmos0_all_six_mutants",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.CmosMutants0",
        "decl": "PhysProofSoC.CmosMutants0.all_six_cmos_mutants_killed",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) refutation of all 6/6 mandatory CMOS hardware mutants: C1 NMOS/PMOS terminal-relative rail-death cascade (k=2 forbidden, k=3 inverted), C2 missing pull-up High-Z, C3 crowbar ShortConflict, C4 perturbed RawVoltSpec collapsed-margin band failure, C5 Buridan metastable forgery, and C6 dual-phase DFF overlap contention + setup/hold violations (300 decls, 95.5 KiB gz, 54.0 ms Wasm).",
    },
    {
        "key": "cmos0_soc014_bundle",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.CmosMutants0",
        "decl": "PhysProofSoC.CmosMutants0.soc014_cmos0_headline_bundle",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) unified SOC-014 Silicon Spine bundle uniting L0 SKY130 mV static discipline -> L0.5 4-valued switch soundness -> Buridan No-Go -> 64-bit SOC-001 vault gate -> SOC-002 master-slave DFF -> SKY130 >500,000x Landauer floor -> 6/6 killed hardware mutants (355 decls, 117.5 KiB gz, 69.5 ms Wasm).",
    },
    {
        "key": "cmos0_landauer_sky130",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.Cmos0",
        "decl": "PhysProofSoC.Cmos0.cmos0_landauer_slice_sky130_300k",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) thermodynamic switching-floor coupling of SOC-004 LandauerTile to SKY130 1.8 V 1 fF CMOS toggles: every erased bit dissipates > 500,000 x k_B T ln 2 at 300 K (174 decls, 44.2 KiB gz, 43.2 ms Wasm).",
    },
    # --- PP-0260: Tier-0 Pure CIC_0 Deterministic Neural Compute & PCC Wire Spine (3 proofs, 0/0/0) ---
    {
        "key": "soc_q411_mac_tile_cic0",
        "pkg": "silicon",
        "tier": "PhysProofSoC · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofSoC.Q411MacTile",
        "decl": "PhysProofSoC.Q411MacTile.soc015_q411_mac_tile_headline_bundle",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) SOC-015 widened saturating Q4.11->Int64 systolic MAC tile: 0-ULP split-K=8 == split-K=1 & arbitrary tree associativity, universal saturation, 4,096-term Int64 headroom, SOC-012 constant-time data-oblivious 4-cycle schedule, and 4/4 hardware mutants refuted.",
    },
    {
        "key": "leanos_pcc_wire_gate_cic0",
        "pkg": "os",
        "tier": "PhysProof OS · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofOS.PccWireGate0",
        "decl": "PhysProofOS.PccWireGate0.pcc_wire_gate0_headline_bundle",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) Two-Speed Canonical Binary Wire Reference Monitor (PP-0260, Verified ROM #9): bijective little-endian wire codec, zero-authority CoT/weights invariance, pre-actuation actus reus safety, and 4/4 JSON wire differentials (duplicate-key, 2^53+1, NUL, trailing bytes) constructively killed.",
    },
    {
        "key": "leanos_q411_pcbm_compiler_cic0",
        "pkg": "os",
        "tier": "PhysProof OS · Tier-0 CIC₀ (<70ms)",
        "audit_tier": "zero_axiom",
        "zero_axioms": True,
        "wasm_profile": "mobile_instant",
        "module": "PhysProofOS.Q411PcbmCompiler0",
        "decl": "PhysProofOS.Q411PcbmCompiler0.q411_pcbm_compiler0_headline_bundle",
        "summary": "Tier-0 Pure CIC_0 (0/0/0) zero-trust Q4.11 ReLU MLP + Simplex RV64IM .pcbm translation validator: universal branchless lowering refinement (0% Python codegen TCB), authorized ECALL exit (a7=93), and 3/3 compiler mutants (1-LSB weight tamper, dropped ReLU, bypassed Simplex fallback) killed.",
    },
    # --- Layer 4: PhysProofOS (16 proofs) + Layer 3: PhysProofISA (4 proofs) ---
    {
        "key": "leanos_stage3_sv39_opt",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 3",
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "decl": "PhysProofOS.Stage3Sv39Ipc.stage3_superopt_boots_ok",
        "summary": "214-insn superopt Stage-3 RV64GC ROM: live 3-level Sv39 (23 walks, ASID 1->2), 7-entry PMP (5 locked), RV64M F_{2^61-1} Wegman-Carter IPC MAC + 1-bit tamper reject + Page Fault (mcause=13) + Vault PMP trap (mcause=5) -> IPC_MAC_REJ_MMU_OK.",
    },
    {
        "key": "leanos_stage3_vault_pmp",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 3",
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "decl": "PhysProofOS.Stage3Sv39Ipc.stage3_booted_pmp_blocks_adversarial_vault_pte",
        "summary": "Stage-3 Defense-in-Depth: even with a live adversarial Domain-B Sv39 PTE mapping VA 0x1000 -> PA 0x8000_1000, PMP1 blocks Vault reads from S/U-mode (mcause=5) while cross-domain VA 0x3000 traps Sv39 (mcause=13).",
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
        "pkg": "isa",
        "tier": "PhysProof ISA · Constant-Time",
        "module": "PhysProofISA.ConstTime",
        "decl": "PhysProofISA.ConstTime.checkBlockCt_trace_sound",
        "summary": "Architectural constant-time taint verifier hoisted to PhysProofISA.ConstTime over Stage3Isa: secret-independent control flow, memory addresses, div/rem operands, and indirect jumps across straight-line blocks, leaf functions, and public-bound loops.",
    },
    {
        "key": "leanos_superopt_equiv",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptEquiv",
        "decl": "PhysProofOS.SuperoptEquiv.superopt_ct_headline_bundle",
        "summary": "Universal C-ABI frame-preserving RV64GC superopt & CT bundle: 12->6 branchless Sv39 PTE leaf (-50% size, CT upgrade over rustc 1.100.0), callee-saved/memory-invariance proofs, CT certification of OTP/wc_mac_block/Horner loop, and kernel-rejected mutants.",
    },
    {
        "key": "leanos_superopt_certs",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptCerts",
        "decl": "PhysProofOS.SuperoptCerts.superopt_certs_headline_bundle",
        "summary": "Offline template-guided RV64I superoptimizer pure-Lean 4 certificates: 4 synthesized branchless CT kernels (encode_pmp_napot_4k 6->5, syscall_authorized 12->5, syscall_required_cap 9->7, stage1_pmpcfg0_is_wx_locked 25->12; 52->29 total, -44.2%) under LeafFuncEquiv + static checkBlockCtOk + 3 kernel-killed mutants (full dynamic LeafFuncAbiCtEquiv CI-gated).",
    },
    {
        "key": "leanos_superopt_rom_splice",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptRomSplice",
        "decl": "PhysProofOS.SuperoptRomSplice.superopt_rom_splice_headline_bundle",
        "summary": "Compositional 5-kernel superopt ROM splicing under locked STAGE1_PMPCFG0=0x9B9D1818: replaces live rustc 1.100.0 kernels with branchless CT superopt kernels (138->109 insns -21.0%, 164->129 cyc -21.3%) with identical SPLICE_OK UART & PMP observables.",
    },
    {
        "key": "leanos_superopt_crypto_certs",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptCryptoCerts",
        "decl": "PhysProofOS.SuperoptCryptoCerts.superopt_crypto_certs_headline_bundle",
        "summary": "Pure-Lean 4 certificates for 7 short branchless CT RV64IM crypto/field/CT kernels, chosen from hand-written candidates (wc_mac_block_p61 48->14, p61_mul 17->9, p61_mod_reduce 10->8, p61_add_mod 8->7, ct_select64 7->6, ct_eq64 5->3, ct_is_zero64 5->2; 100->49 total, zero solver trust) + 4 kernel-killed mutants.",
    },
    {
        "key": "leanos_superopt_chacha20",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptChaChaPoly",
        "decl": "PhysProofOS.SuperoptChaChaPoly.superopt_chacha20_headline_bundle",
        "summary": "RFC 8439 ChaCha20 ARX quarter-round constant-time RV64IM superopt certificate: 25->21 insns (-16.0%), official RFC 8439 §2.1.1 test vector, locked-PMP LeafFuncSysCtEquiv across all 4 words + 2 kernel-rejected mutants (rotl 15, secret beq branch; 3,793 decls, 3.14 MiB gz, 3,152 ms 1T Wasm, 0 bv_decide).",
    },
    {
        "key": "leanos_superopt_poly1305",
        "pkg": "os",
        "tier": "PhysProof OS · Superopt & CT",
        "module": "PhysProofOS.SuperoptChaChaPoly",
        "decl": "PhysProofOS.SuperoptChaChaPoly.superopt_poly1305_headline_bundle",
        "summary": "RFC 8439 Poly1305 F_{2^130-5} 5x26-bit carry propagation & branchless conditional subtraction RV64IM superopt certificate: 67->55 insns (-17.9%), exact boundary c=2^130-5->0 witness, locked-PMP LeafFuncSysCtEquiv across all 5 limbs + 2 kernel-rejected mutants (2^130-4 modulus, secret ld; 3,957 decls, 3.43 MiB gz, 4,260 ms 1T Wasm, 0 bv_decide).",
    },
    {
        "key": "leanos_microkernel_opt",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 2",
        "module": "PhysProofOS.Microkernel",
        "decl": "PhysProofOS.Microkernel.microkernel_superopt_boots_ok",
        "summary": "75-insn superopt RV64GC ECALL microkernel ROM: SYS_OTP_SEAL + zeroize + 3x SYS_UART_PUTC + 5/5 scrubs + Vault trap -> SYS_OK.",
    },
    {
        "key": "leanos_roundtrip_ni",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 2",
        "module": "PhysProofOS.Microkernel",
        "decl": "PhysProofOS.Microkernel.roundtrip_ecall_noninterference",
        "summary": "Round-trip U -> ecall -> M -> mret -> U noninterference of the Stage-2 ECALL model for arbitrary U-mode programs: user mode learns only the capability mask and, if it calls SYS_OTP_SEAL, the pad byte.",
    },
    {
        "key": "leanos_sv39_pmp",
        "pkg": "os",
        "tier": "PhysProof OS · Stage 2B",
        "module": "PhysProofOS.SecurityProof",
        "decl": "PhysProofOS.SecurityProof.sv39_vault_unmapped_pmp_layered",
        "summary": "Defense-in-depth: the PMP blocks Secret Vault & M-ROM even under arbitrary adversarial S-mode Sv39 page tables.",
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
    # --- Layers 1-2: PhysProofSoC (14 proofs, zero OS dependency) ---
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
        "summary": "Cycle-accurate wire-level noninterference under live 3-level Sv39 + 8-entry PMP + custom-0: in the Lean core model, U-mode code learns nothing about the 4 KB Secret Vault for any number of steps up to the first trap, including UART, mmuWalks, and Landauer CSRs.",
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
        "summary": "The Lean model of the 4-phase core (fetch->decode->exec->wb) refines PhysProofISA.Stage3Isa.stepStage3 for the instructions that both have (RV64I with word instructions, four RV64M instructions, Zicsr, S-mode/Sv39, 8-entry PMP).",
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
    {
        "key": "soc_rtl_const_time",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL CT",
        "module": "PhysProofSoC.RtlConstTime",
        "decl": "PhysProofSoC.RtlConstTime.rtl_ct_wasm_bundle",
        "summary": "Cycle-accurate RTL constant-time bridge (PhysProofISA.ConstTime -> RefinementProof -> SocCore): 4-cycle custom-0 pp.mac61 noninterference across all digital control/address wires + fixed-latency RTL vs early-exit multiplier mutant counterexample.",
    },
    {
        "key": "soc_rtl_ir_ct_mul",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL CT",
        "module": "PhysProofSoC.RtlIr",
        "decl": "PhysProofSoC.RtlIr.ir_ct_mul_ctrl_operand_independent",
        "summary": "Synthesizable constant-time Zkt RV64M / pp.mac61 multiply controller AST (pp_ct_mul_ctrl): fixed 4-cycle timing/control outputs (mul_busy, mul_stall, mul_done, early_exit_en=0, next_cycle_cnt) are bit-identical across arbitrary (rs1_val, rs2_val) operand pairs.",
    },
    {
        "key": "soc_rtl_const_time_pmp",
        "pkg": "silicon",
        "tier": "PhysProof-SoC · RTL CT",
        "module": "PhysProofSoC.RtlConstTime",
        "decl": "PhysProofSoC.RtlConstTime.rtl_ct_stage3Pmp_wasm_bundle",
        "summary": "Cycle-accurate locked-PMP RTL constant-time bridge under active 7-entry STAGE3_PMPCFG0 and arbitrary Bare/Sv39 satp: 4-cycle custom-0 pp.mac61 wire noninterference + early-exit multiplier mutant counterexample.",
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


def ensure_nanoda_wasm(cargo: str) -> pathlib.Path:
    crate_dir = REPO_ROOT / "scripts" / "nanoda-wasm"
    wasm_path = crate_dir / "target" / "wasm32-unknown-unknown" / "release" / "nanoda_wasm.wasm"
    if not wasm_path.is_file():
        print("[nanoda-wasm] Building single-threaded wasm32 nanoda_lib 0.4.33 kernel...", flush=True)
        env = dict(os.environ)
        env["RUSTFLAGS"] = f"-C target-feature={WASM_ISA_FEATURES} -C link-arg=-zstack-size=8388608"
        res = subprocess.run(
            [cargo, "build", "--target", "wasm32-unknown-unknown", "--release"],
            cwd=str(crate_dir),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if res.returncode != 0:
            sys.stderr.write(res.stdout)
            raise RuntimeError("Failed to build scripts/nanoda-wasm (ensure `rustup target add wasm32-unknown-unknown`)")
        wasm_opt = shutil.which("wasm-opt") or (
            str(pathlib.Path.home() / ".local" / "bin" / ("wasm-opt.exe" if os.name == "nt" else "wasm-opt"))
            if (pathlib.Path.home() / ".local" / "bin" / ("wasm-opt.exe" if os.name == "nt" else "wasm-opt")).is_file()
            else None
        )
        if wasm_opt:
            tmp_opt = wasm_path.with_suffix(".opt.wasm")
            opt_res = subprocess.run(
                [
                    wasm_opt,
                    "-Oz",
                    "--enable-simd",
                    "--enable-bulk-memory",
                    "--enable-nontrapping-float-to-int",
                    "--enable-sign-ext",
                    "--enable-mutable-globals",
                    "--strip-debug",
                    "--strip-producers",
                    str(wasm_path),
                    "-o",
                    str(tmp_opt),
                ],
                cwd=str(crate_dir),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
            )
            if opt_res.returncode == 0 and tmp_opt.is_file():
                tmp_opt.replace(wasm_path)
            else:
                tmp_opt.unlink(missing_ok=True)
    return wasm_path


def evaluate_wasm_gate(
    key: str,
    raw_bytes: int,
    peak_ram_bytes: int,
    verify_ms: float,
    *,
    max_raw_bytes: int = RAW_MAX_BYTES,
    warn_raw_bytes: int = RAW_WARN_BYTES,
    max_ram_bytes: int = WASM_RAM_MAX_BYTES,
    max_verify_ms: float = WASM_TIME_MAX_MS,
) -> dict[str, Any]:
    """Evaluate a single proof closure against the 3-axis browser Wasm gate."""
    legacy = LEGACY_WASM_CEILINGS.get(key)
    eff_raw = legacy["max_raw_bytes"] if legacy else max_raw_bytes
    eff_ram = legacy["max_ram_bytes"] if legacy else max_ram_bytes
    eff_ms = legacy["max_verify_ms"] if legacy else max_verify_ms

    warnings: list[str] = []
    failures: list[str] = []
    if raw_bytes > warn_raw_bytes:
        warnings.append(f"raw {raw_bytes / 1048576:.2f} MiB > 22.00 MiB warn threshold")
    if raw_bytes > eff_raw:
        failures.append(f"raw {raw_bytes / 1048576:.2f} MiB > {eff_raw / 1048576:.2f} MiB limit")
    if peak_ram_bytes > eff_ram:
        failures.append(f"peak 1T Wasm RAM {peak_ram_bytes / 1_000_000:.1f} MB > {eff_ram / 1_000_000:.1f} MB limit")
    if verify_ms > eff_ms:
        failures.append(f"1T Wasm verify {verify_ms:.0f} ms > {eff_ms:.0f} ms limit")

    if failures:
        status = "FAIL"
    elif legacy:
        status = "LEGACY_PIN"
    elif warnings:
        status = "WARN"
    else:
        status = "PASS"

    return {
        "key": key,
        "status": status,
        "raw_bytes": raw_bytes,
        "raw_mib": round(raw_bytes / 1048576, 2),
        "peak_ram_bytes": peak_ram_bytes,
        "peak_ram_mb": round(peak_ram_bytes / 1_000_000, 1),
        "verify_ms": round(verify_ms, 1),
        "legacy_pin": bool(legacy),
        "legacy_reason": legacy["reason"] if legacy else None,
        "warnings": warnings,
        "failures": failures,
    }


def format_wasm_telemetry_markdown(rows: list[dict[str, Any]]) -> str:
    """Render a compact Markdown 3-axis telemetry table for CI logs and $GITHUB_STEP_SUMMARY."""
    lines = [
        "### Single-Threaded `kernel.wasm` (`nanoda_lib 0.4.33`) 3-Axis Proof-Size Gate",
        "",
        "| Proof Key | Raw (MiB) | Gz (MiB) | Peak 1T Wasm RAM (MB) | 1T Verify (ms) | Status |",
        "| :--- | ---: | ---: | ---: | ---: | :---: |",
    ]
    for r in rows:
        gz_mib = r.get("gz_bytes", 0) / 1048576
        note = f" ({r['legacy_reason']})" if r.get("legacy_reason") else ""
        lines.append(
            f"| `{r['key']}` | {r['raw_mib']:.2f} | {gz_mib:.2f} | {r['peak_ram_mb']:.1f} | {r['verify_ms']:.0f} | **{r['status']}**{note} |"
        )
    passed = sum(1 for r in rows if r["status"] in ("PASS", "WARN", "LEGACY_PIN"))
    warns = sum(1 for r in rows if r["status"] == "WARN")
    fails = sum(1 for r in rows if r["status"] == "FAIL")
    legacy_n = sum(1 for r in rows if r["status"] == "LEGACY_PIN")
    lines.append("")
    lines.append(
        f"**Budget:** Raw `<= 25.00 MiB` (warn `> 22.00 MiB`) · Peak 1T Wasm RAM `<= 256.0 MB` · 1T Verify `<= 5,000 ms` — "
        f"**{passed}/{len(rows)} cleared** (`{warns}` warn, `{legacy_n}` legacy pin, `{fails}` fail)."
    )
    return "\n".join(lines) + "\n"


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


SYSTEM_KEY_PREFIXES = ("leanos_", "soc_", "system_", "cmos0_")
SYSTEM_EXPORTED_KEYS = frozenset(p["key"] for p in SYSTEM_PROOFS)


def build_exported_entry(
    spec: dict[str, Any],
    gz_bytes: int,
    raw_bytes: int,
    entry_tier: str = DEFAULT_TIER,
) -> dict[str, Any]:
    """Build a canonical manifest entry preserving pure-CIC_0 and mobile_instant metadata."""
    key = str(spec["key"])
    entry: dict[str, Any] = {
        "key": key,
        "tier": spec["tier"],
        "module": spec["module"],
        "decl": spec["decl"],
        "summary": spec["summary"],
        "url": f"/proof-{key}.ndjson.gz",
        "gz_bytes": gz_bytes,
        "raw_bytes": raw_bytes,
    }
    if entry_tier == "zero_axiom" or spec.get("zero_axioms"):
        entry["zero_axioms"] = True
    if spec.get("wasm_profile"):
        entry["wasm_profile"] = str(spec["wasm_profile"])
    return entry


def canonicalize_merged_proofs(
    base_entries: list[dict[str, Any]],
    exported_entries: list[dict[str, Any]],
) -> list[dict[str, Any]]:
    """Deterministically order merged proofs as [PhysProof] + [cmos0_*] + [system] with 0 duplicates."""
    seen: set[str] = set()
    clean_base: list[dict[str, Any]] = []
    exported_keys = {str(p.get("key", "")) for p in exported_entries} | SYSTEM_EXPORTED_KEYS
    for p in base_entries:
        k = str(p.get("key", ""))
        if not k or k in exported_keys or k in seen:
            continue
        seen.add(k)
        clean_base.append(p)
    cmos_entries: list[dict[str, Any]] = []
    other_sys: list[dict[str, Any]] = []
    for p in exported_entries:
        k = str(p.get("key", ""))
        if not k or k in seen:
            continue
        seen.add(k)
        if k.startswith("cmos0_"):
            cmos_entries.append(p)
        else:
            other_sys.append(p)
    return clean_base + cmos_entries + other_sys


def load_base_physproof_entries(merge_manifest: pathlib.Path | None, endpoint: str) -> list[dict[str, Any]]:
    """The PhysProof entries of `merge_manifest`, or else of the public list.

    Raises if there are none: publishing replaces the public list, and what is missing here would vanish from it.
    """
    if merge_manifest and merge_manifest.is_file():
        doc = json.loads(merge_manifest.read_text(encoding="utf-8"))
        entries = [p for p in doc.get("proofs", []) if p.get("key") not in SYSTEM_EXPORTED_KEYS]
        if entries:
            return entries
    try:
        req = urllib.request.Request(
            f"{endpoint.rstrip('/')}/proofs.json?nocache=1",
            headers={"User-Agent": USER_AGENT},
        )
        with urllib.request.urlopen(req, timeout=15) as resp:
            doc = json.loads(resp.read().decode("utf-8"))
        entries = [p for p in doc.get("proofs", []) if p.get("key") not in SYSTEM_EXPORTED_KEYS]
        if entries:
            return entries
        reason = "it has no PhysProof entries"
    except Exception as exc:
        reason = repr(exc)
    raise RuntimeError(
        f"Could not load the public list of proofs from {endpoint.rstrip('/')}/proofs.json: {reason}. "
        "Without it, publishing would take the PhysProof proofs off the site. "
        "Export again later, or pass a copy of the list with --merge-manifest"
    )


def verify_export_dir(out_dir: pathlib.Path, keys: list[str]) -> dict[str, Any]:
    """Check a directory of exported closures and return its `proofs.json`.

    Raises unless
      1. `SHA256SUMS.txt` exists, covers every expected system proof key, and matches
         every `.ndjson.gz` byte-for-byte.
      2. `wasm-gate-report.json` exists, has `passed == True`, `failures == []`, and
         covers every expected proof key with status in `{"PASS", "WARN"}`. Its arithmetic
         gate result must name the same SHA-256, so it was reached for these very bytes.
      3. `proofs.json` exists and parses cleanly as a `ppl-proofs-v1` manifest.
    """
    sums_path = out_dir / "SHA256SUMS.txt"
    if not sums_path.is_file():
        raise RuntimeError(f"Missing {sums_path}")
    recorded_sums: dict[str, str] = {}
    for line in sums_path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        parts = line.split()
        if len(parts) != 2:
            raise RuntimeError(f"Malformed SHA256SUMS line: {line!r}")
        recorded_sums[parts[1]] = parts[0].lower()

    for key in keys:
        fname = f"{key}.ndjson.gz"
        if fname not in recorded_sums:
            raise RuntimeError(f"Missing checksum entry for {fname} in SHA256SUMS.txt")
        fpath = out_dir / fname
        if not fpath.is_file():
            raise RuntimeError(f"Missing proof artifact: {fpath}")
        actual = hashlib.sha256(fpath.read_bytes()).hexdigest().lower()
        if actual != recorded_sums[fname]:
            raise RuntimeError(f"SHA-256 mismatch for {fname}: expected {recorded_sums[fname]}, got {actual}")

    gate_path = out_dir / "wasm-gate-report.json"
    if not gate_path.is_file():
        raise RuntimeError(f"Missing {gate_path}")
    gate_doc = json.loads(gate_path.read_text(encoding="utf-8"))
    if gate_doc.get("passed") is not True or gate_doc.get("failures"):
        raise RuntimeError(f"Refusing to publish: wasm-gate-report.json did not pass ({gate_doc.get('failures')})")
    gate_by_key = {row.get("key"): row for row in gate_doc.get("proofs", []) if isinstance(row, dict)}
    for key in keys:
        row = gate_by_key.get(key)
        if not row or row.get("status") not in ("PASS", "WARN"):
            raise RuntimeError(f"Refusing to publish: missing/failed Wasm gate entry for {key}")
        if (row.get("arithmetic") or {}).get("gz_sha256") != recorded_sums[f"{key}.ndjson.gz"]:
            raise RuntimeError(f"Refusing to publish: {key} has not passed the arithmetic gate in this version")

    manifest_path = out_dir / "proofs.json"
    if not manifest_path.is_file():
        raise RuntimeError(f"Missing {manifest_path}")
    manifest_doc = json.loads(manifest_path.read_text(encoding="utf-8"))
    if manifest_doc.get("schema") != "ppl-proofs-v1" or not isinstance(manifest_doc.get("proofs"), list):
        raise RuntimeError("Invalid proofs.json manifest schema")
    return manifest_doc


def publish_verified_dir(
    out_dir: pathlib.Path,
    endpoint: str,
    token: str,
    *,
    put_fn: Any = put_r2,
    expected_keys: list[str] | None = None,
) -> int:
    """Publish pre-verified `.ndjson.gz` closures + `proofs.json` without running Lean."""
    token = token.strip()
    if not token:
        raise RuntimeError("--publish-only requires PHYSPROOF_SYNC_TOKEN")
    keys = expected_keys if expected_keys is not None else [p["key"] for p in SYSTEM_PROOFS]
    manifest_doc = verify_export_dir(out_dir, keys)

    for key in keys:
        gz_bytes = (out_dir / f"{key}.ndjson.gz").read_bytes()
        put_fn(endpoint, token, f"proofs/{key}.ndjson.gz", gz_bytes, "application/gzip")
    manifest_bytes = (out_dir / "proofs.json").read_bytes()
    put_fn(endpoint, token, "proofs/manifest.json", manifest_bytes, "application/json; charset=utf-8")
    print(
        f"[PUBLISH-ONLY] Verified SHA-256 + Wasm gate & synced {len(keys)} proof closures + "
        f"{len(manifest_doc['proofs'])}-proof proofs/manifest.json to R2.",
        flush=True,
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description="Export, native-verify & 3-axis kernel.wasm-gate all physproof-system proof closures")
    ap.add_argument("--out-dir", type=pathlib.Path, default=REPO_ROOT / "build" / "proofs")
    ap.add_argument("--keys", type=str, default="", help="Optional comma-separated subset of proof keys")
    ap.add_argument("--skip-build", action="store_true", help="Skip `lake build` before exporting")
    ap.add_argument("--skip-wasm-gate", action="store_true", help="Skip single-threaded kernel.wasm 3-axis verification gate (not permitted in CI)")
    ap.add_argument("--wasm-path", type=pathlib.Path, default=None, help="Optional prebuilt nanoda_lib 0.4.33 kernel.wasm binary")
    ap.add_argument("--wasm-max-ms", type=float, default=WASM_TIME_MAX_MS, help="Override 1T Wasm verify ceiling in ms (default: 5000)")
    ap.add_argument("--summary-md", type=pathlib.Path, default=None, help="Optional Markdown file to append 3-axis telemetry table (also auto-appends to $GITHUB_STEP_SUMMARY)")
    ap.add_argument("--merge-manifest", type=pathlib.Path, default=None, help="Existing proofs.json to merge with (writes merged proofs.json to --out-dir and updates --write-manifest if set)")
    ap.add_argument("--jobs", type=int, default=4, help="Closures to export and natively verify at a time (default: 4)")
    ap.add_argument("--no-merge", action="store_true", help="Do not write the merged proofs.json, which reads the list of PhysProof closures from --endpoint")
    ap.add_argument("--write-manifest", type=pathlib.Path, default=None, help="Optional path to write merged proofs.json (e.g. ../physproof-live/public/data/proofs.json)")
    ap.add_argument("--publish", action="store_true", help="PUT all verified closures + merged proofs/manifest.json to R2 (blocked if 3-axis Wasm gate fails)")
    ap.add_argument("--publish-only", action="store_true", help="Verify SHA256SUMS.txt & wasm-gate-report.json in --out-dir and publish to R2 with zero Lean/Lake execution (isolated CI job)")
    ap.add_argument("--signature-pins", type=pathlib.Path, default=REPO_ROOT / "scripts" / "headline_signature_pins.json", help="Canonical Layer 1 NDJSON target-type SHA-256 pin file")
    ap.add_argument(
        "--no-pin-check",
        action="store_true",
        help="Export new or changed statements so that `ndjson_signature_gate.py --audit-dir DIR --update-pins` can pin them (not with --publish)",
    )
    ap.add_argument(
        "--tier",
        choices=("kernel_pure", "zero_axiom"),
        default=DEFAULT_TIER,
        help="Verification trust tier (default: kernel_pure; zero_axiom enforces CIC_0)",
    )
    ap.add_argument("--endpoint", default=os.environ.get("PHYSPROOF_SYNC_URL", DEFAULT_ENDPOINT))
    args = ap.parse_args()

    if args.publish_only:
        token = (os.environ.get("PHYSPROOF_SYNC_TOKEN") or os.environ.get("SYNC_TOKEN") or "").strip()
        try:
            return publish_verified_dir(args.out_dir, args.endpoint, token)
        except Exception as exc:
            raise SystemExit(f"ERROR: {exc}") from exc

    if args.publish and args.skip_wasm_gate:
        raise SystemExit("ERROR: --publish cannot be combined with --skip-wasm-gate (3-axis Wasm gate is mandatory for R2 publish)")

    if args.publish and args.no_merge:
        raise SystemExit("ERROR: --publish needs the merged proofs.json; leave out --no-merge")
    if args.publish and args.no_pin_check:
        raise SystemExit("ERROR: --publish cannot be combined with --no-pin-check")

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
    node_bin: str | None = None
    wasm_bin: pathlib.Path | None = None
    wasm_runner = REPO_ROOT / "scripts" / "wasm_verify_gate.mjs"
    if not args.skip_wasm_gate:
        node_bin = find_bin("node")
        wasm_bin = args.wasm_path.resolve() if args.wasm_path else ensure_nanoda_wasm(cargo)
        if not wasm_bin.is_file():
            raise FileNotFoundError(f"Wasm kernel binary not found: {wasm_bin}")
        print(
            f"[export] Using leanexport={leanexport_bin}, nanoda_verify={nanoda_bin}, kernel_wasm={wasm_bin}",
            flush=True,
        )
    else:
        print(f"[export] Using leanexport={leanexport_bin} and nanoda_verify={nanoda_bin} (Wasm gate skipped)", flush=True)

    args.out_dir.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(REPO_ROOT / "scripts"))
    import arithmetic_gate as ag  # noqa: E402
    import ndjson_signature_gate as nsg  # noqa: E402

    nsg.run_self_test()
    ag.check_build("nanoda-verify", nanoda_bin)
    if node_bin and wasm_bin:
        ag.check_build("kernel.wasm", node_bin, wasm_runner, "--wasm", wasm_bin)
    sig_pins = json.loads(args.signature_pins.read_text(encoding="utf-8"))["proofs"]
    unpinned = [spec["key"] for spec in selected if spec["key"] not in sig_pins]
    if unpinned and not args.no_pin_check:
        raise RuntimeError(f"No signature pin for {unpinned} in {args.signature_pins}")
    exported_entries: list[dict[str, Any]] = []
    wasm_rows: list[dict[str, Any]] = []
    gate_failures: list[str] = []
    checksums: list[str] = []
    t_all = time.monotonic()

    def export_and_check(spec: dict[str, Any]) -> tuple[int, bytes, dict[str, Any], dict[str, Any], float]:
        """Export, audit, compress and natively verify one closure: raw size, archive, audit, report, seconds."""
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

        # Layer 1 Epistemic Gate (CNL-20261209-F1FD + CNL-20261214-7FEF): recursive NDJSON binder/tier audit + SHA-256 pin check
        entry_tier = resolve_entry_tier(spec, args.tier)
        sig_res = nsg.audit_ndjson_bytes(
            raw,
            decl,
            expected_pin=None if args.no_pin_check else sig_pins[key],
            tier=entry_tier,
        )
        if not sig_res["ok"]:
            raise RuntimeError(f"Layer 1 NDJSON signature gate REJECTED {key} ({decl}, tier={entry_tier}): {sig_res['findings']}")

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
        v_errs = validate_verify_report_for_tier(
            vrep, key, entry_tier, sig_res=sig_res, engine_label="nanoda_lib 0.4.33"
        )
        if v_errs:
            raise RuntimeError(f"nanoda_lib 0.4.33 audit failed for {key} (tier={entry_tier}): {v_errs}")
        return len(raw), gz, sig_res, vrep, time.monotonic() - t0

    exported: list[tuple[int, bytes, dict[str, Any], dict[str, Any], float]] = []
    with ThreadPoolExecutor(args.jobs) as pool:
        for spec, result in zip(selected, pool.map(export_and_check, selected)):
            exported.append(result)
            print(f"  [{len(exported):02d}/{len(selected):02d}] exported and natively verified {spec['key']} ({result[-1]:.1f}s)", flush=True)

    # Serially, because work on other cores would distort the Wasm latencies
    for idx, (spec, (raw_bytes, gz, sig_res, vrep, seconds)) in enumerate(zip(selected, exported), start=1):
        key, decl = spec["key"], spec["decl"]
        entry_tier = resolve_entry_tier(spec, args.tier)
        out_gz = args.out_dir / f"{key}.ndjson.gz"
        t0 = time.monotonic()
        wasm_note = ""
        if node_bin and wasm_bin:
            samples_ms: list[float] = []
            while not samples_ms or (min(samples_ms) > args.wasm_max_ms and len(samples_ms) < WASM_TIME_SAMPLES):
                wproc = subprocess.run(
                    [node_bin, str(wasm_runner), "--wasm", str(wasm_bin), "--input", str(out_gz), "--target", decl],
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    text=True,
                )
                if wproc.returncode != 0:
                    sys.stderr.write(wproc.stdout + "\n" + wproc.stderr + "\n")
                    raise RuntimeError(f"kernel.wasm (nanoda_lib 0.4.33) REJECTED {key} ({decl})")
                wrep = json.loads(wproc.stdout.strip())
                w_errs = validate_verify_report_for_tier(
                    wrep, key, entry_tier, sig_res=sig_res, engine_label="kernel.wasm"
                )
                if w_errs:
                    raise RuntimeError(f"kernel.wasm audit failed for {key} (tier={entry_tier}): {w_errs}")
                samples_ms.append(float(wrep["verify_ms"]))
            eval_row = evaluate_wasm_gate(
                key,
                raw_bytes,
                int(wrep["peak_wasm_ram_bytes"]),
                min(samples_ms),
                max_verify_ms=args.wasm_max_ms,
            )
            eval_row["verify_ms_samples"] = samples_ms
            eval_row["gz_bytes"] = len(gz)
            eval_row["decls_checked"] = int(wrep.get("decls_checked", vrep["decls_checked"]))
            wasm_rows.append(eval_row)
            for wmsg in eval_row["warnings"]:
                print(f"  [WARN] {key}: {wmsg}", flush=True)
            for fmsg in eval_row["failures"]:
                gate_failures.append(f"{key}: {fmsg}")
                print(f"  [GATE FAIL] {key}: {fmsg}", file=sys.stderr, flush=True)
            wasm_note = (
                f" | wasm1T={eval_row['peak_ram_mb']:.1f} MB, {eval_row['verify_ms']:.0f} ms [{eval_row['status']}]"
            )

        sha = hashlib.sha256(gz).hexdigest()
        checksums.append(f"{sha}  {key}.ndjson.gz")
        dt = round(seconds + time.monotonic() - t0, 2)
        print(
            f"  [{idx:02d}/{len(selected):02d}] VERIFIED {key} ({decl}): "
            f"{vrep['decls_checked']} decls, axioms={vrep['axioms']}, "
            f"{len(gz):,} B gz / {raw_bytes:,} B raw ({dt}s){wasm_note}",
            flush=True,
        )
        exported_entries.append(build_exported_entry(spec, len(gz), raw_bytes, entry_tier))

    # After the loop for the same reason
    print(f"[arithmetic] Checking that {len(selected)} closures do not redefine native arithmetic...", flush=True)
    t0 = time.monotonic()
    arithmetic = ag.check_closures(
        [
            (spec["key"], args.out_dir / f"{spec['key']}.ndjson.gz", spec["decl"], resolve_entry_tier(spec, args.tier))
            for spec in selected
        ],
        nanoda_bin,
    )
    print(f"[arithmetic] {len(arithmetic)}/{len(selected)} closures passed ({time.monotonic() - t0:.0f}s)", flush=True)
    for row in wasm_rows:
        row["arithmetic"] = arithmetic[row["key"]]

    toolchain = (REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("leanprover/lean4:", "")
    sys_manifest = {
        "schema": "ppl-system-proofs-v1",
        "engine": "nanoda_lib 0.4.33 (native + wasm32)" if wasm_rows else "nanoda_lib 0.4.33 (native)",
        "exporter": f"lean4export 3.1.0 (Lean {toolchain})",
        "proof_count": len(exported_entries),
        "proofs": exported_entries,
    }
    (args.out_dir / "system-proofs.json").write_text(json.dumps(sys_manifest, indent=2) + "\n", encoding="utf-8")
    (args.out_dir / "SHA256SUMS.txt").write_text("\n".join(checksums) + "\n", encoding="utf-8")

    if wasm_rows:
        gate_report = {
            "schema": "ppl-wasm-gate-v1",
            "engine": "nanoda_lib 0.4.33 (wasm32 1T)",
            "budgets": {
                "raw_warn_bytes": RAW_WARN_BYTES,
                "raw_max_bytes": RAW_MAX_BYTES,
                "peak_wasm_ram_max_bytes": WASM_RAM_MAX_BYTES,
                "verify_max_ms": args.wasm_max_ms,
            },
            # An export without the pin check is only for making new pins; `verify_export_dir` must refuse it.
            "passed": not gate_failures and not args.no_pin_check,
            "failures": gate_failures + (["signature pins were not checked (--no-pin-check)"] if args.no_pin_check else []),
            "proofs": wasm_rows,
        }
        (args.out_dir / "wasm-gate-report.json").write_text(
            json.dumps(gate_report, indent=2) + "\n", encoding="utf-8"
        )
        table_md = format_wasm_telemetry_markdown(wasm_rows)
        print("\n" + table_md, flush=True)
        if args.summary_md:
            args.summary_md.parent.mkdir(parents=True, exist_ok=True)
            with args.summary_md.open("a", encoding="utf-8") as fh:
                fh.write("\n" + table_md)
        gh_summary = os.environ.get("GITHUB_STEP_SUMMARY", "").strip()
        if gh_summary:
            with open(gh_summary, "a", encoding="utf-8") as fh:
                fh.write("\n" + table_md)
        if gate_failures:
            print("ERROR: 3-axis browser Wasm proof-size gate FAILED (blocking R2 publish):", file=sys.stderr)
            for msg in gate_failures:
                print(f"  - {msg}", file=sys.stderr)
            return 1

    # Build merged manifest when all system closures were exported.
    merged_manifest: dict[str, Any] | None = None
    if len(exported_entries) == len(SYSTEM_PROOFS) and not args.no_merge:
        try:
            base_entries = load_base_physproof_entries(args.merge_manifest, args.endpoint)
        except RuntimeError as exc:
            # A list from an earlier export must not be published with the closures of this one.
            (args.out_dir / "proofs.json").unlink(missing_ok=True)
            raise SystemExit(f"ERROR: {exc}") from exc
        merged_manifest = {
            "schema": "ppl-proofs-v1",
            "engine": "nanoda_lib 0.4.33 (wasm32)",
            "exporter": f"lean4export 3.1.0 (Lean {toolchain})",
            "proofs": canonicalize_merged_proofs(base_entries, exported_entries),
        }
        merged_txt = json.dumps(merged_manifest, indent=2) + "\n"
        (args.out_dir / "proofs.json").write_text(merged_txt, encoding="utf-8")
        if args.write_manifest:
            args.write_manifest.write_text(merged_txt, encoding="utf-8")
            print(f"[manifest] Updated {args.write_manifest} ({len(merged_manifest['proofs'])} total proofs)", flush=True)
    elif args.no_merge:
        # A merged manifest that is already here belongs to an earlier export.
        (args.out_dir / "proofs.json").unlink(missing_ok=True)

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
