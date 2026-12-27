#!/usr/bin/env python3
"""Cross-Repo Arena 2 Quantum-to-PQC-to-Silicon Spec Digest Verifier.

Pure Python >= 3.10 standard library (zero third-party dependencies).
Compares the constants in `SPEC_CONSTANTS` with the Lean sources, checks that the named theorems
exist, and compares the Wasm size limits with those of `scripts/export_proofs.py`, without coupling
`silicon/` to `os/` or bloating `leanos_superopt_poly1305`. It does not export or measure the closure:

  - L6 Quantum Info (`PhysProof/Foundations/QuantumCrypto/RenyiPrivacyAmplification.lean`):
      `condRenyiOptExt_iid_conditioned_chain_rule`, `dupuis_renyi_error_exponent_iid`,
      `wcMac61_isExactTwoUniversal`. This file is in the PhysProof repository and is checked only
      with `--physproof-root`; otherwise the report says `"physproof_checked": false`
  - L3 ISA (`isa/PhysProofISA/ItsCrypto.lean`):
      `P61 = 2^61 - 1`, `wcMac61`
  - L4 OS PQC (`os/PhysProofOS/SuperoptPQC.lean`):
      ML-KEM-768 constants `MLKEM_Q = 3329`, `MLKEM_QINV_BV = 3327`, `MLKEM_BARRETT_V_BV = 20159`
  - L2 Silicon RTL (`silicon/PhysProofSoC/{RtlIr,Mac61Tile,CtMulMutantArena}.lean`):
      `pp_ct_mul_ctrl` 4-cycle fixed latency, `P61_BV64 = 0x1FFFFFFFFFFFFFFF`, and
      3/3 constructive RTL timing-leakage mutant refutations (`M1` rs1==0 early exit,
      `M2` rs2==0 stall drop, `M3` rs1[63]==0 MSB 2-cycle skip) in isolated closure
      `PhysProofSoC.CtMulMutantArena.ct_mul_mutant_arena_wasm_bundle`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

SYSTEM_ROOT = Path(__file__).resolve().parent.parent.parent

SPEC_CONSTANTS: dict[str, Any] = {
    "schema": "physproof-arena2-spec-digest/v1",
    "its_mac61": {
        "modulus_name": "P61",
        "modulus_expr": "2^61 - 1",
        "modulus_int": (1 << 61) - 1,
        "hw_mask_hex": "0x1FFFFFFFFFFFFFFF",
    },
    "mlkem_768": {
        "q": 3329,
        "qinv": 3327,
        "barrett_v": 20159,
        "barrett_r_hex": "0x02000000",
    },
    "pp_ct_mul_ctrl": {
        "module_name": "pp_ct_mul_ctrl",
        "fixed_latency_cycles": 4,
        "isolated_wasm_closure_key": "soc_ct_mul_mutant_arena",
        "isolated_wasm_decl": "PhysProofSoC.CtMulMutantArena.ct_mul_mutant_arena_wasm_bundle",
        "max_isolated_raw_bytes": 25 * 1024 * 1024,
        "warn_isolated_raw_bytes": 22 * 1024 * 1024,
        "mutants": [
            {
                "id": "M1_Mutant11",
                "def": "ctMulMutant_rs1ZeroEarlyExit",
                "theorem": "mutant1_rs1_zero_leaks_timing",
                "attack_vector": "secret rs1_val == 0 triggers early_exit_en = 1 on cycle 0",
            },
            {
                "id": "M2_Mutant12",
                "def": "ctMulMutant_rs2ZeroSkipStall",
                "theorem": "mutant2_rs2_zero_leaks_timing",
                "attack_vector": "secret rs2_val == 0 suppresses mul_stall and freezes next_cycle_cnt",
            },
            {
                "id": "M3_Mutant13",
                "def": "ctMulMutant_msbBranchLatency",
                "theorem": "mutant3_msb_branch_leaks_timing",
                "attack_vector": "secret rs1_val[63] == 0 retires 2 cycles early at cycle_cnt = 1",
            },
        ],
    },
}


def _check_wasm_limits() -> list[str]:
    """The Wasm size limits in `SPEC_CONSTANTS` must be those that `scripts/export_proofs.py` enforces."""
    sys.path.insert(0, str(SYSTEM_ROOT / "scripts"))
    import export_proofs as ep

    ctrl = SPEC_CONSTANTS["pp_ct_mul_ctrl"]
    return [
        f"SPEC_CONSTANTS: {key} is {ctrl[key]}, scripts/export_proofs.py has {limit}"
        for key, limit in (("max_isolated_raw_bytes", ep.RAW_MAX_BYTES), ("warn_isolated_raw_bytes", ep.RAW_WARN_BYTES))
        if ctrl[key] != limit
    ]


def _check_patterns(path: Path, checks: list[tuple[str, str]]) -> tuple[list[str], str]:
    if not path.is_file():
        return [f"missing required file: {path.name}"], ""
    txt = path.read_text(encoding="utf-8")
    digest = hashlib.sha256(txt.encode("utf-8")).hexdigest()
    errs: list[str] = []
    for label, pattern in checks:
        if not re.search(pattern, txt, re.MULTILINE):
            errs.append(f"{path.name}: missing expected {label}")
    return errs, digest


def verify_arena2_spec_digest(
    system_root: Path = SYSTEM_ROOT,
    physproof_root: Path | None = None,
) -> dict[str, Any]:
    """Verify cross-repo Arena 2 constant & theorem parity and return deterministic SHA-256 digest."""
    errors: list[str] = _check_wasm_limits()
    file_digests: dict[str, str] = {}
    mac, mlkem, ctrl = (SPEC_CONSTANTS[k] for k in ("its_mac61", "mlkem_768", "pp_ct_mul_ctrl"))
    if mac["modulus_int"] != int(mac["hw_mask_hex"], 16):
        errors.append("SPEC_CONSTANTS: modulus_int differs from hw_mask_hex")
    base, exp, minus = (int(n) for n in re.findall(r"\d+", mac["modulus_expr"]))
    if mac["modulus_int"] != base**exp - minus:
        errors.append("SPEC_CONSTANTS: modulus_int differs from modulus_expr")

    system_checks: list[tuple[str, Path, list[tuple[str, str]]]] = [
        (
            "isa_its_crypto",
            system_root / "isa" / "PhysProofISA" / "ItsCrypto.lean",
            [
                ("P61 Mersenne prime definition", rf"def\s+{mac['modulus_name']}\b.*{base}\s*\^\s*{exp}\s*-\s*{minus}\b"),
                ("wcMac61 definition", r"def\s+wcMac61\b"),
                ("wcMac61 universal theorem", r"theorem\s+wcMac61_universal_unique_key\b"),
            ],
        ),
        (
            "os_superopt_pqc",
            system_root / "os" / "PhysProofOS" / "SuperoptPQC.lean",
            [
                (f"MLKEM_Q = {mlkem['q']}", rf"def\s+MLKEM_Q\s*:\s*Int\s*:=\s*{mlkem['q']}\b"),
                (
                    f"MLKEM_QINV_BV = {mlkem['qinv']}#64",
                    rf"def\s+MLKEM_QINV_BV\s*:\s*BitVec\s+64\s*:=\s*{mlkem['qinv']}#64",
                ),
                (
                    f"MLKEM_BARRETT_V_BV = {mlkem['barrett_v']}#64",
                    rf"def\s+MLKEM_BARRETT_V_BV\s*:\s*BitVec\s+64\s*:=\s*{mlkem['barrett_v']}#64",
                ),
                (
                    f"MLKEM_BARRETT_R_BV = {mlkem['barrett_r_hex']}#64",
                    rf"def\s+MLKEM_BARRETT_R_BV\s*:\s*BitVec\s+64\s*:=\s*{mlkem['barrett_r_hex']}#64",
                ),
                ("ML-KEM NTT butterfly theorem", r"theorem\s+mlkem_ntt_butterfly_rv64_equiv\b"),
                ("ML-KEM wrong QINV mutant rejected", r"theorem\s+mutant_mlkem_wrong_qinv_3328_rejected\b"),
                ("ML-KEM secret branch mutant rejected", r"theorem\s+mutant_mlkem_secret_branch_blt_rejected\b"),
            ],
        ),
        (
            "silicon_mac61_tile",
            system_root / "silicon" / "PhysProofSoC" / "Mac61Tile.lean",
            [
                ("P61_BV64 mask", rf"def\s+P61_BV64\s*:\s*BitVec\s+64\s*:=\s*{mac['hw_mask_hex']}#64"),
                ("hwMac61_eq_wcMac61", r"theorem\s+hwMac61_eq_wcMac61\b"),
            ],
        ),
        (
            "silicon_rtl_ir",
            system_root / "silicon" / "PhysProofSoC" / "RtlIr.lean",
            [
                ("pp_ct_mul_ctrl module", rf'name\s*:=\s*"{ctrl["module_name"]}"'),
                ("operand independence theorem", r"theorem\s+ir_ct_mul_ctrl_operand_independent\b"),
                ("fixed 4-cycle schedule theorem", r"theorem\s+ir_ct_mul_ctrl_fixed_latency_schedule\b"),
                (
                    f"multiply done in cycle {ctrl['fixed_latency_cycles']}",
                    r"theorem\s+ir_ct_mul_ctrl_fixed_latency_schedule\b(?:(?!:= by)[\s\S])*"
                    rf'"cycle_cnt" = {ctrl["fixed_latency_cycles"] - 1}#128 →\s*[^→]*"mul_done" = 1#128',
                ),
            ],
        ),
        (
            "silicon_ct_mul_mutant_arena",
            system_root / "silicon" / "PhysProofSoC" / "CtMulMutantArena.lean",
            [
                *((f"{m['id'][:2]} mutant", rf"def\s+{m['def']}\b") for m in ctrl["mutants"]),
                *((f"{m['id'][:2]} refutation", rf"theorem\s+{m['theorem']}\b") for m in ctrl["mutants"]),
                ("isolated Wasm bundle", rf"theorem\s+{ctrl['isolated_wasm_decl'].rsplit('.', 1)[1]}\b"),
            ],
        ),
    ]

    for key, fpath, checks in system_checks:
        errs, dig = _check_patterns(fpath, checks)
        errors.extend(errs)
        if dig:
            file_digests[key] = dig

    # Verify silicon/CtMulMutantArena.lean stays isolated from os/ (zero SuperoptChaChaPoly / SuperoptPQC imports)
    arena_p = system_root / "silicon" / "PhysProofSoC" / "CtMulMutantArena.lean"
    if arena_p.is_file():
        arena_txt = arena_p.read_text(encoding="utf-8")
        if re.search(r"^\s*import\s+PhysProofOS\.", arena_txt, re.MULTILINE):
            errors.append("CtMulMutantArena.lean violates 4-package diamond by importing PhysProofOS.*")

    if physproof_root is not None:
        q_path = physproof_root / "PhysProof" / "Foundations" / "QuantumCrypto" / "RenyiPrivacyAmplification.lean"
        q_errs, q_dig = _check_patterns(
            q_path,
            [
                ("Dupuis theorem 8", r"theorem\s+dupuis_renyi_privacy_amplification\b"),
                ("Dupuis error exponent", r"theorem\s+dupuis_renyi_error_exponent\b"),
                ("i.i.d. conditioned chain rule", r"theorem\s+condRenyiOptExt_iid_conditioned_chain_rule\b"),
                ("i.i.d. Dupuis error exponent", r"theorem\s+dupuis_renyi_error_exponent_iid\b"),
                ("wcMac61 exact 2-universal", r"theorem\s+wcMac61_isExactTwoUniversal\b"),
            ],
        )
        errors.extend(q_errs)
        if q_dig:
            file_digests["physproof_renyi_pa"] = q_dig

    canonical_payload = json.dumps(
        {"spec": SPEC_CONSTANTS, "file_digests": file_digests},
        sort_keys=True,
        separators=(",", ":"),
    )
    spec_sha256 = hashlib.sha256(canonical_payload.encode("utf-8")).hexdigest()

    return {
        "ok": len(errors) == 0,
        "schema": SPEC_CONSTANTS["schema"],
        "spec_sha256": spec_sha256,
        "spec": SPEC_CONSTANTS,
        "file_digests": file_digests,
        "physproof_checked": physproof_root is not None,
        "errors": errors,
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Verify Arena 2 Quantum-to-PQC-to-Silicon cross-repo spec digest.")
    ap.add_argument("--system-root", type=Path, default=SYSTEM_ROOT)
    ap.add_argument("--physproof-root", type=Path, default=None)
    args = ap.parse_args(argv)

    rep = verify_arena2_spec_digest(args.system_root.resolve(), args.physproof_root.resolve() if args.physproof_root else None)
    print(json.dumps(rep, indent=2))
    if not rep["physproof_checked"]:
        print("note: the PhysProof half was not checked (no --physproof-root)", file=sys.stderr)
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
