#!/usr/bin/env python3
"""Layer 2 Indigenous Epistemic Gate Runner (`run_epistemic_sweep.py`).

Ratified by Executive Council CNL-20261209-F1FD:
  - ZERO TOML mirror: parses the canonical CI theorem lists directly from
    `.github/workflows/ci-os.yml`, `silicon/scripts/soc_loop.py`, and
    `.github/workflows/ci-silicon.yml`.
  - ZERO `unsafe`, ZERO `enableInitializersExecution`, ZERO Mathlib/Batteries:
    runs pure `Lean.Meta` `scripts/epistemic_gate_core.lean` via `lake env lean`.
  - Runs package sweeps in parallel (and folds `--self-test` into the first
    Lean invocation so CI overhead stays well under the 15 s budget).
  - Enforces exact two-sided confinement of known redundant underscore/anonymous
    explicit `Prop` binders so zero unpinned unused hypotheses can enter.
"""
from __future__ import annotations

import argparse
import ast
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
CORE_LEAN = REPO_ROOT / "scripts" / "epistemic_gate_core.lean"
CI_OS_YML = REPO_ROOT / ".github" / "workflows" / "ci-os.yml"
CI_SILICON_YML = REPO_ROOT / ".github" / "workflows" / "ci-silicon.yml"
SOC_LOOP_PY = REPO_ROOT / "silicon" / "scripts" / "soc_loop.py"

# Exact two-sided confinement of known benign redundant underscore Prop hypotheses.
# Any newly introduced or removed underscore/unused-anon Prop binder fails closed.
PINNED_UNDERSCORE_BY_PKG: dict[str, list[str]] = {
    "os": [
        "PhysProofOS.Microkernel.cap_uart_enforcement",
        "PhysProofOS.Microkernel.roundtrip_ecall_noninterference",
        "PhysProofOS.SecurityProof.umode_vault_integrity",
    ],
    "silicon": [],
    "integration": [],
    "os-aeneas": [],
}

PINNED_UNUSED_ANON_BY_PKG: dict[str, list[str]] = {
    "os": [],
    "silicon": [],
    "integration": [],
    "os-aeneas": [],
}


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    if elan_lake.is_file():
        return str(elan_lake)
    raise RuntimeError("Could not locate `lake` on PATH or in ~/.elan/bin")


def _extract_heredoc_block(text: str, marker_prefix: str) -> str:
    pattern = re.compile(
        rf"cat\s*>\s*{re.escape(marker_prefix)}\s*<<'EOF'\s*\n(.*?)\n\s*EOF",
        re.DOTALL,
    )
    m = pattern.search(text)
    if not m:
        raise RuntimeError(f"Could not find heredoc block for {marker_prefix}")
    return m.group(1)


def _parse_imports_and_axioms(block: str) -> tuple[list[str], list[str]]:
    imports: list[str] = []
    theorems: list[str] = []
    for raw in block.splitlines():
        line = raw.strip()
        if line.startswith("import "):
            mod = line[len("import ") :].strip()
            if mod and mod not in imports:
                imports.append(mod)
        elif line.startswith("#print axioms "):
            thm = line[len("#print axioms ") :].strip()
            if thm and thm not in theorems:
                theorems.append(thm)
    return imports, theorems


def _parse_soc_loop_lists() -> tuple[list[tuple[str, str]], list[tuple[str, str]]]:
    tree = ast.parse(SOC_LOOP_PY.read_text(encoding="utf-8"), filename=str(SOC_LOOP_PY))
    silicon: list[tuple[str, str]] = []
    integration: list[tuple[str, str]] = []
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "SILICON_THEOREMS":
                    silicon = [tuple(x) for x in ast.literal_eval(node.value)]
                elif isinstance(tgt, ast.Name) and tgt.id == "INTEGRATION_THEOREMS":
                    integration = [tuple(x) for x in ast.literal_eval(node.value)]
    if not silicon or not integration:
        raise RuntimeError(f"Failed to parse SILICON_THEOREMS/INTEGRATION_THEOREMS from {SOC_LOOP_PY}")
    return silicon, integration


def load_package_specs() -> dict[str, tuple[pathlib.Path, list[str], list[str]]]:
    ci_os_txt = CI_OS_YML.read_text(encoding="utf-8")
    os_imports, os_thms = _parse_imports_and_axioms(_extract_heredoc_block(ci_os_txt, "/tmp/ci_axioms.lean"))
    if (REPO_ROOT / "os" / "PhysProofOS" / "SuperoptChaChaPoly.lean").is_file():
        if "PhysProofOS.SuperoptChaChaPoly" not in os_imports:
            os_imports.append("PhysProofOS.SuperoptChaChaPoly")
        for _thm in (
            "PhysProofOS.SuperoptChaChaPoly.opt_chacha20_qr_valid_frame",
            "PhysProofOS.SuperoptChaChaPoly.ref_chacha20_qr_valid_frame",
            "PhysProofOS.SuperoptChaChaPoly.opt_chacha20_qr_rfc8439_test_vector",
            "PhysProofOS.SuperoptChaChaPoly.opt_chacha20_qr_ct_ok",
            "PhysProofOS.SuperoptChaChaPoly.opt_chacha20_qr_ct_trace_pmp",
            "PhysProofOS.SuperoptChaChaPoly.opt_chacha20_qr_sys_ct_equiv",
            "PhysProofOS.SuperoptChaChaPoly.poly1305_two_pass_and_step3_exact",
            "PhysProofOS.SuperoptChaChaPoly.opt_poly1305_reduce_valid_frame",
            "PhysProofOS.SuperoptChaChaPoly.ref_poly1305_reduce_valid_frame",
            "PhysProofOS.SuperoptChaChaPoly.opt_poly1305_reduce_boundary_zero",
            "PhysProofOS.SuperoptChaChaPoly.opt_poly1305_reduce_ct_ok",
            "PhysProofOS.SuperoptChaChaPoly.opt_poly1305_reduce_ct_trace_pmp",
            "PhysProofOS.SuperoptChaChaPoly.opt_poly1305_reduce_sys_ct_equiv",
            "PhysProofOS.SuperoptChaChaPoly.mutant_chacha20_rot15_rejected",
            "PhysProofOS.SuperoptChaChaPoly.mutant_chacha20_secret_branch_rejected",
            "PhysProofOS.SuperoptChaChaPoly.mutant_poly1305_mod_minus4_rejected",
            "PhysProofOS.SuperoptChaChaPoly.mutant_poly1305_secret_load_rejected",
            "PhysProofOS.SuperoptChaChaPoly.superopt_chacha_poly_headline_bundle",
        ):
            if _thm not in os_thms:
                os_thms.append(_thm)
    os_imports.append("PhysProofOS.SuperoptPQC")
    os_thms += [
        f"PhysProofOS.SuperoptPQC.{name}"
        for name in (
            "mlkem_montgomery_rv64_equiv",
            "mlkem_barrett_rv64_equiv",
            "mlkem_ntt_butterfly_rv64_equiv",
            "x25519_cswap_rv64_equiv",
            "x25519_fold51_rv64_equiv",
            "keccak_chi_lane_rv64_equiv",
            "keccak_chi_row_rv64_equiv",
            "keccak_theta_d_rv64_equiv",
            "superopt_pqc_headline_bundle",
        )
    ]
    aeneas_imports, aeneas_thms = _parse_imports_and_axioms(
        _extract_heredoc_block(ci_os_txt, "/tmp/ci_aeneas_axioms.lean")
    )

    sil_pairs, int_pairs = _parse_soc_loop_lists()
    sil_imports = list(dict.fromkeys(m for m, _ in sil_pairs))
    sil_thms = [t for _, t in sil_pairs]

    ci_sil_txt = CI_SILICON_YML.read_text(encoding="utf-8")
    c0_imports, c0_thms = _parse_imports_and_axioms(
        _extract_heredoc_block(ci_sil_txt, "/tmp/ci_custom0_axioms.lean")
    )
    int_imports = list(dict.fromkeys([m for m, _ in int_pairs] + c0_imports))
    int_thms = list(dict.fromkeys([t for _, t in int_pairs] + c0_thms))

    return {
        "os": (REPO_ROOT / "os", os_imports, os_thms),
        "silicon": (REPO_ROOT / "silicon", sil_imports, sil_thms),
        "integration": (REPO_ROOT / "integration", int_imports, int_thms),
        "os-aeneas": (REPO_ROOT / "os-aeneas", aeneas_imports, aeneas_thms),
    }


def _lean_name_array(names: list[str]) -> str:
    if not names:
        return "#[]"
    return "#[\n    " + ",\n    ".join(f"`{n}" for n in names) + "\n  ]"


def _lean_str_array(items: list[str]) -> str:
    if not items:
        return "#[]"
    escaped = [s.replace("\\", "\\\\").replace('"', '\\"') for s in items]
    return "#[\n    " + ",\n    ".join(f'"{s}"' for s in escaped) + "\n  ]"


def build_driver_source(
    pkg: str,
    imports: list[str],
    theorems: list[str],
    *,
    run_self_test: bool,
) -> str:
    core_src = CORE_LEAN.read_text(encoding="utf-8")
    lines = core_src.splitlines()
    if lines and lines[0].strip() == "import Lean":
        core_body = "\n".join(lines[1:])
    else:
        core_body = core_src

    header = "\n".join(["import Lean"] + [f"import {m}" for m in imports])
    self_test_cmd = "\nrun_elab PhysProofSystem.EpistemicGate.runSelfTests\n" if run_self_test else ""
    pinned_under = _lean_str_array(PINNED_UNDERSCORE_BY_PKG.get(pkg, []))
    pinned_anon = _lean_str_array(PINNED_UNUSED_ANON_BY_PKG.get(pkg, []))
    thms_arr = _lean_name_array(theorems)

    footer = f"""
{self_test_cmd}
run_elab do
  let cfg : PhysProofSystem.EpistemicGate.AuditConfig := {{
    theorems := {thms_arr}
    pinnedUnderscorePropDecls := {pinned_under}
    pinnedUnusedAnonPropDecls := {pinned_anon}
  }}
  PhysProofSystem.EpistemicGate.runAuditSuite "{pkg}" cfg
"""
    return f"{header}\n{core_body}\n{footer}"


def run_package_sweep(
    lake_bin: str,
    pkg: str,
    pkg_dir: pathlib.Path,
    imports: list[str],
    theorems: list[str],
    *,
    run_self_test: bool,
    timeout: int,
) -> tuple[str, int, str, float, int]:
    t0 = time.monotonic()
    src = build_driver_source(pkg, imports, theorems, run_self_test=run_self_test)
    with tempfile.NamedTemporaryFile(
        mode="w",
        suffix=f"_epistemic_{pkg.replace('-', '_')}.lean",
        encoding="utf-8",
        newline="\n",
        delete=False,
    ) as tf:
        tf.write(src)
        tmp_path = pathlib.Path(tf.name)
    try:
        proc = subprocess.run(
            [lake_bin, "env", "lean", str(tmp_path)],
            cwd=str(pkg_dir),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        dt = time.monotonic() - t0
        return pkg, proc.returncode, proc.stdout.strip(), dt, len(theorems)
    finally:
        tmp_path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Layer 2 Zero-unsafe Lean.Meta Epistemic Gate Sweep for physproof-system"
    )
    parser.add_argument(
        "--pkg",
        action="append",
        choices=["os", "silicon", "integration", "os-aeneas"],
        help="Package(s) to audit (repeatable). Defaults to os, silicon, integration.",
    )
    parser.add_argument(
        "--include-aeneas",
        action="store_true",
        help="Also include os-aeneas when using default package selection.",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        help="Run the built-in adversarial self-test suite inside withoutModifyingEnv.",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=3,
        help="Maximum parallel package sweeps (default: 3).",
    )
    parser.add_argument(
        "--timeout",
        type=int,
        default=180,
        help="Per-package Lean invocation timeout in seconds.",
    )
    args = parser.parse_args()

    lake_bin = find_lake()
    specs = load_package_specs()

    if args.pkg:
        selected = list(dict.fromkeys(args.pkg))
    else:
        selected = ["os", "silicon", "integration"]
        if args.include_aeneas:
            selected.append("os-aeneas")

    t_start = time.monotonic()
    results: list[tuple[str, int, str, float, int]] = []
    max_workers = max(1, min(args.jobs, len(selected)))
    with ThreadPoolExecutor(max_workers=max_workers) as pool:
        futs = []
        for idx, pkg in enumerate(selected):
            pkg_dir, imports, thms = specs[pkg]
            futs.append(
                pool.submit(
                    run_package_sweep,
                    lake_bin,
                    pkg,
                    pkg_dir,
                    imports,
                    thms,
                    run_self_test=(args.self_test and idx == 0),
                    timeout=args.timeout,
                )
            )
        for fut in futs:
            results.append(fut.result())

    total_dt = time.monotonic() - t_start
    total_thms = 0
    failed = False
    for pkg, rc, out, dt, count in results:
        total_thms += count
        if out:
            for line in out.splitlines():
                print(f"[{pkg}] {line}")
        if rc != 0:
            failed = True
            print(f"[{pkg}] FAILED (exit {rc}, {dt:.2f}s)", file=sys.stderr)
        else:
            print(f"[{pkg}] OK ({count} theorems in {dt:.2f}s)")

    if failed:
        print(f"Layer 2 Epistemic Gate FAILED in {total_dt:.2f}s.", file=sys.stderr)
        return 1

    print(
        f"Layer 2 Epistemic Gate ALL PASSED: {total_thms} theorems across {len(selected)} package(s) "
        f"in {total_dt:.2f}s wall-clock (0 unsafe, 0 enableInitializersExecution, 0 TOML mirrors)."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
