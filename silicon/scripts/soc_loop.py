#!/usr/bin/env python3
"""Autonomous PhysProof-SoC v0.2 Verification, Mutant-Rejection, EDA & Live-Stream Gatekeeper.

Executes the deterministic hardware verification conveyor:
  1. Lean 4 kernel build (`lake build`) + strict `#print axioms` audit (0 sorryAx, 0 ofReduceBool)
  2. Hardware mutant suite: Lean must reject the design property for every mutant, prove its
     negation from a concrete counterexample, and accept the same proof for the real design
  3. Deterministic Verilog-2005 & ROM emission (`lake exe emit_soc`)
  4. Cycle-accurate `#![no_std]` Rust/Wasm twin verification (`cargo test` + `wasm32`)
  5. Linux EDA (when available on Colab / GitHub Actions): Verilator lint, Icarus Verilog TB,
     Yosys Lattice ECP5 synthesis + real LUT/FF/DSP counts, and compositional `yosys equiv` (11 modules)
  6. Emits `build/soc.json` (zero fake data) and optionally streams live to `physproof.thisness.us`

An EDA stage whose tool is missing is reported as `skipped`, never as passed. `--require-eda`
(used in CI, implied by `--publish`) turns every EDA status other than `pass` into a failure.
"""
from __future__ import annotations

import argparse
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
import urllib.parse
import urllib.request
from dataclasses import dataclass
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
INTEGRATION_ROOT = ROOT.parent / "integration"
DEFAULT_ENDPOINT = "https://physproof.thisness.us/"
USER_AGENT = "physproof-soc-loop/0.2"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_LEAN_TB_VECTORS = 1601

SILICON_THEOREMS = [
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_vault_gate_blocks_non_mmode"),
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_pmp_lock_byte_immutable"),
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_custom0_zeroize_traps_non_mmode"),
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_custom0_mac61_decodes_clean"),
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_ct_mul_ctrl_operand_independent"),
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_ct_mul_ctrl_fixed_latency_schedule"),
    ("PhysProofSoC.RtlIr", "PhysProofSoC.RtlIr.ir_q411_mac_tile_ct_operand_independent"),
    ("PhysProofSoC.Q411MacTile", "PhysProofSoC.Q411MacTile.soc015_q411_mac_tile_headline_bundle"),
    ("PhysProofSoC.Mac61Tile", "PhysProofSoC.Mac61Tile.hwMersenne61Fold_toNat_eq_mod"),
    ("PhysProofSoC.Mac61Tile", "PhysProofSoC.Mac61Tile.hwMac61_eq_wcMac61"),
    ("PhysProofSoC.Mac61Tile", "PhysProofSoC.Mac61Tile.hwMac61_universal_unique_key"),
    ("PhysProofSoC.Mac61Ir", "PhysProofSoC.Mac61Ir.ir_mac61_tag_eq_hwMac61"),
    ("PhysProofSoC.Mac61Ir", "PhysProofSoC.Mac61Ir.ir_mac61_verify_ok"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.ir_mac61_seq_outputs"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.ir_mac61_seq_step"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.mac61_seq_correct"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.mac61_seq_eq_wcMac61"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.ir_mac61_seq_correct"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.mac61_seq_latency_data_independent"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.mac61_seq_trace_data_independent"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.ir_mac61_seq_control_data_independent"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.mac61_seq_positive_witness"),
    ("PhysProofSoC.Mac61Seq", "PhysProofSoC.Mac61Seq.mac61_seq_mutant_wrong"),
    ("PhysProofSoC.TbVectors", "PhysProofSoC.TbVectors.totalVectorCount_eq"),
    ("PhysProofSoC.LandauerTile", "PhysProofSoC.LandauerTile.bitErasures_le_bitToggles"),
    ("PhysProofSoC.LandauerTile", "PhysProofSoC.LandauerTile.bitErasures_zeroize_exact"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_vault_ce_low_in_non_mmode"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_vault_ce_low_in_umode"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_inst_refines_stepStage3"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_inst_refines_stepSecure"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_umode_inst_refines_stepStage3"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_n_umode_insts_refines_runStage3"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_umode_code_refines_runStage3"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.nonvacuous_rtl_n_umode_insts_refines_runStage3_witness"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_sv39_separates_page_fault_from_vault_pmp_fault"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.writePmpCfg0Locked_preserves_locked8"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_pmp_lock_wire_immutable"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_custom0_mac61_eq_wcMac61"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_mmode_exact"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_custom0_zeroize_traps_non_mmode"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_vault_zeroize_clears_slot"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_mac61_mmio_refines_itscrypto"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.rtl_cycle_vault_noninterference"),
    ("PhysProofSoC.RefinementProof", "PhysProofSoC.RefinementProof.nonvacuous_rtl_cycle_vault_noninterference_witness"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.decodeSoc_eq_stage3_of_not_illegal"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_checkBlockCt_trace_sound"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_checkLeafCt_trace_sound"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_checkLoopCt_trace_sound"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_custom0_mac61_ct_trace_sound"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_early_exit_mul_mutant_breaks_ct"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_const_time_headline_bundle"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_ct_wasm_bundle"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_checkLeafCt_trace_sound_stage3Pmp"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_checkLoopCt_trace_sound_stage3Pmp"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_custom0_mac61_ct_trace_sound_stage3Pmp"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_early_exit_mul_mutant_breaks_ct_stage3Pmp"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_const_time_stage3Pmp_headline_bundle"),
    ("PhysProofSoC.RtlConstTime", "PhysProofSoC.RtlConstTime.rtl_ct_stage3Pmp_wasm_bundle"),
]

INTEGRATION_THEOREMS = [
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_phase1_superopt_boots_ok"),
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_stage1_superopt_boots_pmp_ok"),
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_stage2_superopt_boots_sys_ok"),
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_stage3_baseline_boots_ok"),
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_stage3_superopt_boots_ok"),
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_soc_tile_selftest_passes"),
    ("PhysProofSystem.BootVerification", "PhysProofSystem.BootVerification.rtl_custom0_rom_passes"),
]

HEADLINE_THEOREMS = SILICON_THEOREMS + INTEGRATION_THEOREMS

_SCRUB_PATTERNS = (
    (re.compile(r"[A-Za-z]:\\Users\\[^\\\s\"'`]+", re.IGNORECASE), "<home>"),
    (re.compile(r"/Users/[A-Za-z0-9._-]+"), "<home>"),
    (re.compile(r"/home/[A-Za-z0-9._-]+"), "<home>"),
)


def scrub(text: str) -> str:
    out = text
    for rx, repl in _SCRUB_PATTERNS:
        out = rx.sub(repl, out)
    return out


def find_bin(name: str, extra_dirs: list[pathlib.Path] | None = None) -> str | None:
    found = shutil.which(name)
    if found:
        return found
    for d in extra_dirs or []:
        cand = d / (f"{name}.exe" if os.name == "nt" else name)
        if cand.is_file():
            return str(cand)
    return None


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


def sanitized_subprocess_env(base_env: dict[str, str] | None = None) -> dict[str, str]:
    """Return a copy of `base_env` stripped of tokens, secrets, and auth variables."""
    src = os.environ if base_env is None else base_env
    clean: dict[str, str] = {}
    for k, v in src.items():
        ku = k.upper()
        if ku.startswith("PHYSPROOF_") or any(tok in ku for tok in _SENSITIVE_ENV_SUBSTRINGS):
            continue
        clean[k] = v
    return clean


def run_cmd(cmd: list[str], cwd: pathlib.Path = ROOT, timeout: int = 300) -> tuple[int, str, float]:
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            cmd,
            cwd=str(cwd),
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
        )
        dt = round(time.monotonic() - t0, 3)
        return proc.returncode, proc.stdout, dt
    except subprocess.TimeoutExpired as exc:
        dt = round(time.monotonic() - t0, 3)
        return 124, f"TIMEOUT after {timeout}s: {' '.join(cmd)}\n{exc.stdout or ''}", dt


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def stream_event(
    endpoint: str,
    room: str,
    token: str,
    *,
    kind: str,
    text: str,
    module: str = "PhysProofSoC.RefinementProof",
    active: bool = True,
) -> None:
    if not token:
        return
    parsed = urllib.parse.urlsplit(endpoint)
    q = [(k, v) for k, v in urllib.parse.parse_qsl(parsed.query, keep_blank_values=True) if k != "room"]
    q.append(("room", room))
    url = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, parsed.path or "/", urllib.parse.urlencode(q), ""))
    safe_kind = kind if kind in ("thinking", "tool", "lean", "status") else "status"
    payload = {
        "session_id": "physproof-soc-loop",
        "active": active,
        "active_module": module,
        "model": "PhysProof-SoC Gatekeeper",
        "events": [
            {
                "kind": safe_kind,
                "module": module,
                "model": "PhysProof-SoC Gatekeeper",
                "text": scrub(text)[:4096],
                "ts": int(time.time() * 1000),
            }
        ],
    }
    req = urllib.request.Request(
        url,
        data=json.dumps(payload, ensure_ascii=False).encode("utf-8"),
        method="POST",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json; charset=utf-8",
            "X-PhysProof-Op": "ingest",
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=10) as resp:
            resp.read()
    except Exception as exc:
        print(f"[stream warn] {exc}", file=sys.stderr)


def publish_r2_file(
    endpoint: str,
    token: str,
    target_file: str,
    data: bytes,
    content_type: str = "application/json; charset=utf-8",
) -> bool:
    if not token:
        return False
    req = urllib.request.Request(
        endpoint,
        data=data,
        method="PUT",
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": content_type,
            "X-PhysProof-File": target_file,
            "User-Agent": USER_AGENT,
        },
    )
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            resp.read()
        return True
    except Exception as exc:
        print(f"[publish warn] {target_file}: {exc}", file=sys.stderr)
        return False


def _probe_axioms(lake: str, pkg_dir: pathlib.Path, theorems: list[tuple[str, str]]) -> tuple[bool, float, list[dict[str, Any]]]:
    imports = sorted({mod for mod, _ in theorems})
    lines = [f"import {m}" for m in imports] + [""]
    lines += [f"#print axioms {thm}" for _, thm in theorems]
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(ROOT / "build"), delete=False, encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
        probe_path = pathlib.Path(f.name)
    try:
        rc, out, dt = run_cmd([lake, "env", "lean", str(probe_path)], cwd=pkg_dir)
    finally:
        probe_path.unlink(missing_ok=True)

    results = []
    ok_all = rc == 0
    for mod, thm in theorems:
        m = re.search(rf"'{re.escape(thm)}'\s+depends\s+on\s+axioms:\s*\[(.*?)\]", out, re.DOTALL)
        no_ax = re.search(rf"'{re.escape(thm)}'\s+does\s+not\s+depend\s+on\s+any\s+axioms", out, re.DOTALL)
        if no_ax:
            axioms: list[str] = []
        elif m:
            axioms = [a.strip() for a in m.group(1).split(",") if a.strip()]
        else:
            axioms = ["MISSING_IN_OUTPUT"]
            ok_all = False
        forbidden = [a for a in axioms if a not in ALLOWED_AXIOMS]
        if forbidden:
            ok_all = False
        results.append(
            {
                "module": mod,
                "theorem": thm,
                "axioms": axioms,
                "pure_kernel": len(forbidden) == 0,
            }
        )
    return ok_all, dt, results


def stage_lean_axioms(lake: str) -> dict[str, Any]:
    ok1, dt1, res1 = _probe_axioms(lake, ROOT, SILICON_THEOREMS)
    ok2, dt2, res2 = _probe_axioms(lake, INTEGRATION_ROOT, INTEGRATION_THEOREMS)
    results = res1 + res2
    return {
        "passed": ok1 and ok2,
        "elapsed_s": round(dt1 + dt2, 3),
        "theorem_count": len(results),
        "theorems": results,
    }


REQUIRED_HW_MUTANTS = (
    "Mutant01_DropPmpLockLatch.lean",
    "Mutant02_VaultCeLeakInUmode.lean",
    "Mutant03_UnmaskedVaultRdata.lean",
    "Mutant04_SkipVaultZeroize.lean",
    "Mutant05_BrokenP61Fold.lean",
    "Mutant06_WxAllowDataExec.lean",
    "Mutant07_DropPmpHighLockLatch.lean",
    "Mutant08_Sv39BypassVaultPmpCheck.lean",
    "Mutant09_CustomZeroizeAllowedInUmode.lean",
    "Mutant10_RtlCtEarlyExitMul.lean",
    "Mutant11_RtlIrEarlyExitMul.lean",
    "Mutant12_Q411TruncateToI16.lean",
    "Mutant13_Q411SkipSaturation.lean",
    "Mutant14_Q411EarlyExitZeroWeight.lean",
    "Mutant15_Q411SplitKNonAssocRound.lean",
)


# Lean 4.37 prints `file:line:col: error: message`, or `error(lean.unknownIdentifier): message`
# for errors that have a name.
_LEAN_ERROR = re.compile(r"^(?P<file>.+?):(?P<line>\d+):\d+: error(?:\((?P<tag>[^)]*)\))?: ?(?P<msg>.*)$")

# Only these messages mean "the statement could not be proved". Everything else (unknown name,
# type mismatch, syntax, import, `decide` failing to reduce) says that the script itself is broken.
_MUTANT_PROOF_REJECTIONS: tuple[re.Pattern[str], ...] = (
    re.compile(r"unsolved goals"),
    re.compile(r"Tactic `decide` proved that the proposition"),
    re.compile(r"omega could not prove"),
    re.compile(r"The `rfl` tactic failed"),
)


class MutantFormatError(ValueError):
    """The mutant file lacks a part that the mutant check needs."""


@dataclass(frozen=True)
class MutantFile:
    """The parts of a `Mutants/MutantNN_*.lean` file.

    Each file states one property `Spec` of a design, then has, in this order:
      `-- CONTROL: <mutant> => <real design>`
      `theorem <rejected> : Spec <mutant>`          (must fail)
      `theorem <counterexample> : ¬ Spec <mutant>`  (must be proved)
    """

    source: str
    namespace: str
    mutant: str
    real: str
    rejected: str
    counterexample: str
    span: tuple[int, int]  # lines of the rejected theorem, first and last

    @classmethod
    def parse(cls, source: str) -> "MutantFile":
        def need(pattern: str, what: str) -> re.Match[str]:
            found = list(re.finditer(pattern, source, re.MULTILINE))
            if len(found) != 1:
                raise MutantFormatError(f"expected exactly one {what}, found {len(found)}")
            return found[0]

        namespace = need(r"^namespace (\S+)$", "`namespace`").group(1)
        control = need(r"^-- CONTROL: (\S+) => (\S+)$", "`-- CONTROL: <mutant> => <real>` line")
        mutant, real = control.groups()
        if mutant == real:
            raise MutantFormatError(f"the control design is the mutant itself: {mutant}")
        rejected = need(rf"^theorem (\S+) : Spec {re.escape(mutant)} := by$", f"`theorem _ : Spec {mutant}`")
        counter = need(rf"^theorem (\S+) : ¬ Spec {re.escape(mutant)} := by$", f"`theorem _ : ¬ Spec {mutant}`")
        block_end = source.rfind("/--", rejected.end(), counter.start())
        if not control.end() < rejected.start() < counter.start() or block_end < 0:
            raise MutantFormatError("expected the CONTROL line, the rejected theorem, then the counterexample")
        return cls(
            source=source,
            namespace=namespace,
            mutant=mutant,
            real=real,
            rejected=f"{namespace}.{rejected.group(1)}",
            counterexample=f"{namespace}.{counter.group(1)}",
            span=(source.count("\n", 0, rejected.start()) + 1, source.count("\n", 0, block_end)),
        )

    def mutant_source(self) -> str:
        return f"{self.source.rstrip()}\n\n#print axioms {self.counterexample}\n"

    def control_source(self) -> str:
        """The rejected theorem with its script, stated for the real design; the rest is unchanged."""
        lines = self.source.splitlines()
        first, last = self.span
        name = re.compile(rf"(?<![\w.]){re.escape(self.mutant)}(?![\w.])")
        block = [name.sub(self.real, ln) for ln in lines[first - 1 : last]]
        return "\n".join(lines[: first - 1] + block + ["", f"end {self.namespace}", "", f"#print axioms {self.rejected}", ""])


def lean_errors(out: str) -> list[tuple[int, str, str]]:
    """All error messages in Lean output as (line, tag, first line of the message)."""
    found = []
    for ln in out.splitlines():
        m = _LEAN_ERROR.match(ln.strip())
        if m:
            found.append((int(m["line"]), m["tag"] or "", m["msg"].strip()))
    return found


def classify_mutant_result(rc: int, out: str, span: tuple[int, int] | None = None) -> tuple[bool, str, str]:
    """Fail-closed classification of a hardware mutant Lean elaboration check.

    Counts as killed only if Lean exits with 1 and every error it reports is a rejected proof,
    located in `span` (the lines of the theorem that must fail) when a span is given.
    """
    err_lines = [ln.strip() for ln in out.splitlines() if re.search(r"\berror(\([^)]*\))?:", ln)]
    first_line = err_lines[0] if err_lines else (out.splitlines()[0].strip() if out.splitlines() else "")
    diag = scrub(first_line)[:260]
    if rc == 0:
        return False, "survived", diag or "Mutant compiled with rc=0 (NOT killed)"
    if rc == 124 or "TIMEOUT after" in out:
        return False, "error_timeout", diag or f"TIMEOUT (rc={rc}) — fail-closed, NOT counted as killed"
    if rc != 1 or not err_lines:
        return False, "error_unrecognized_failure", diag or f"Unrecognized failure (rc={rc}) — fail-closed"
    errors = lean_errors(out)
    if len(errors) != len(err_lines):
        return False, "error_unrecognized_failure", diag
    for line, tag, msg in errors:
        shown = scrub(f"line {line}: error{f'({tag})' if tag else ''}: {msg}")[:260]
        if tag or not any(pat.match(msg) for pat in _MUTANT_PROOF_REJECTIONS):
            return False, "error_infra_or_syntax", shown
        if span is not None and not span[0] <= line <= span[1]:
            return False, "error_outside_theorem", shown
    return True, "killed_proof_rejected", diag


def axioms_of(out: str, theorem: str) -> list[str] | None:
    """Axioms that `#print axioms <theorem>` reported in `out`, or None if it did not report any result."""
    name = re.escape(theorem)
    if re.search(rf"'{name}'\s+does\s+not\s+depend\s+on\s+any\s+axioms", out):
        return []
    m = re.search(rf"'{name}'\s+depends\s+on\s+axioms:\s*\[(.*?)\]", out, re.DOTALL)
    return [a.strip() for a in m.group(1).split(",") if a.strip()] if m else None


def run_lean_source(lake: str, source: str, shown_as: str) -> tuple[int, str, float]:
    """Check `source` with Lean; messages name `shown_as` instead of the temporary file."""
    (ROOT / "build").mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=str(ROOT / "build"), delete=False, encoding="utf-8") as f:
        f.write(source)
        path = pathlib.Path(f.name)
    try:
        rc, out, dt = run_cmd([lake, "env", "lean", str(path)])
    finally:
        path.unlink(missing_ok=True)
    return rc, out.replace(str(path), shown_as), dt


def check_mutant(lake: str, name: str, source: str) -> dict[str, Any]:
    """Run one mutant file and its control; see `MutantFile` for what each must show."""
    shown = f"PhysProofSoC/Mutants/{name}"
    entry: dict[str, Any] = {
        "id": pathlib.Path(name).stem,
        "file": shown,
        "killed_by_lean": False,
        "status": "error_bad_format",
        "elapsed_s": 0.0,
        "diagnostic": "",
    }
    try:
        mf = MutantFile.parse(source)
    except MutantFormatError as exc:
        return entry | {"diagnostic": str(exc)}

    rc, out, dt = run_lean_source(lake, mf.mutant_source(), shown)
    killed, status, diagnostic = classify_mutant_result(rc, out, mf.span)
    cx_axioms = axioms_of(out, mf.counterexample)
    cx_ok = cx_axioms is not None and set(cx_axioms) <= ALLOWED_AXIOMS

    rc_c, out_c, dt_c = run_lean_source(lake, mf.control_source(), f"{shown} (control: {mf.real})")
    ctl_axioms = axioms_of(out_c, mf.rejected)
    ctl_ok = rc_c == 0 and ctl_axioms is not None and set(ctl_axioms) <= ALLOWED_AXIOMS

    if killed and not cx_ok:
        killed, status = False, "error_counterexample_not_proved"
        diagnostic = f"{mf.counterexample}: axioms {cx_axioms}"
    elif killed and not ctl_ok:
        killed, status = False, "error_control_failed"
        first = next((ln.strip() for ln in out_c.splitlines() if "error" in ln), f"rc={rc_c}, axioms {ctl_axioms}")
        diagnostic = f"the same proof fails for {mf.real}: {scrub(first)[:220]}"
    return entry | {
        "killed_by_lean": killed,
        "status": status,
        "elapsed_s": dt,
        "diagnostic": diagnostic,
        "counterexample": {"theorem": mf.counterexample, "proved": cx_ok, "axioms": cx_axioms},
        "control": {"design": mf.real, "passed": ctl_ok, "elapsed_s": dt_c, "axioms": ctl_axioms},
    }


def stage_mutants(lake: str) -> dict[str, Any]:
    mut_dir = ROOT / "PhysProofSoC" / "Mutants"
    mut_files = sorted(mut_dir.glob("Mutant*.lean"))
    present = {mf.name for mf in mut_files}
    missing = [name for name in REQUIRED_HW_MUTANTS if name not in present]
    entries = []
    for name in missing:
        entries.append(
            {
                "id": pathlib.Path(name).stem,
                "file": f"PhysProofSoC/Mutants/{name}",
                "killed_by_lean": False,
                "status": "error_missing_file",
                "elapsed_s": 0.0,
                "diagnostic": f"MISSING required hardware mutant file: {name}",
            }
        )
    for mf in mut_files:
        entries.append(check_mutant(lake, mf.name, mf.read_text(encoding="utf-8")))
    return {
        "passed": bool(entries) and all(e["killed_by_lean"] for e in entries),
        "killed_count": sum(1 for e in entries if e["killed_by_lean"]),
        "total_count": len(entries),
        "controls_passed": sum(1 for e in entries if e.get("control", {}).get("passed")),
        "counterexamples_proved": sum(1 for e in entries if e.get("counterexample", {}).get("proved")),
        "mutants": entries,
    }


def print_mutants(mutants: dict[str, Any]) -> None:
    total = mutants["total_count"]
    print(
        f"[2/5 HW MUTANTS] {'PASS' if mutants['passed'] else 'FAIL'} ({mutants['killed_count']}/{total} killed by Lean 4, "
        f"{mutants['counterexamples_proved']}/{total} counterexamples proved, {mutants['controls_passed']}/{total} controls passed)"
    )
    if not mutants["passed"]:
        print(json.dumps(mutants, indent=2))


def stage_rust_wasm() -> dict[str, Any]:
    extra = [pathlib.Path.home() / ".cargo" / "bin"]
    if os.environ.get("CARGO_HOME"):
        extra.insert(0, pathlib.Path(os.environ["CARGO_HOME"]) / "bin")
    cargo = find_bin("cargo", extra)
    if not cargo:
        return {"status": "skipped_missing_cargo", "passed": False}
    crate_dir = ROOT / "crates" / "soc-wasm"
    rc_t, out_t, dt_t = run_cmd([cargo, "test"], cwd=crate_dir)
    rc_w, out_w, dt_w = run_cmd([cargo, "build", "--target", "wasm32-unknown-unknown", "--release"], cwd=crate_dir)
    wasm_path = crate_dir / "target" / "wasm32-unknown-unknown" / "release" / "physproof_soc_wasm.wasm"
    wasm_opt = find_bin("wasm-opt", [pathlib.Path.home() / ".local" / "bin"])
    if rc_w == 0 and wasm_opt and wasm_path.is_file():
        tmp_opt = wasm_path.with_suffix(".opt.wasm")
        rc_opt, _, _ = run_cmd(
            [
                wasm_opt,
                "-Oz",
                "--enable-bulk-memory",
                "--enable-sign-ext",
                "--enable-nontrapping-float-to-int",
                "--enable-mutable-globals",
                "--strip-debug",
                "--strip-producers",
                str(wasm_path),
                "-o",
                str(tmp_opt),
            ],
            cwd=crate_dir,
        )
        if rc_opt == 0 and tmp_opt.is_file():
            tmp_opt.replace(wasm_path)
        else:
            tmp_opt.unlink(missing_ok=True)
    wasm_bytes = wasm_path.stat().st_size if wasm_path.is_file() else 0
    m_pass = re.search(r"test result: ok\. (\d+) passed", out_t)
    tests_passed = int(m_pass.group(1)) if m_pass else 0
    return {
        "status": "verified" if (rc_t == 0 and rc_w == 0) else "failed",
        "passed": rc_t == 0 and rc_w == 0,
        "tests_passed": tests_passed,
        "test_elapsed_s": dt_t,
        "wasm_build_elapsed_s": dt_w,
        "wasm_size_bytes": wasm_bytes,
        "wasm_sha256": sha256_file(wasm_path) if wasm_path.is_file() else "",
        "wire_sample_stride": 56,
    }


def stage_linux_eda() -> dict[str, Any]:
    rtl = ROOT / "rtl" / "physproof_soc.v"
    tb = ROOT / "rtl" / "tb_physproof_soc.v"
    needs = {"verilator": ["verilator"], "iverilog_tb": ["iverilog", "vvp"], "yosys_ecp5": ["yosys"], "yosys_equiv": ["yosys"]}
    eda: dict[str, Any] = {
        stage: {"status": "skipped", "reason": f"not found in PATH: {', '.join(t for t in tools if not find_bin(t))}"}
        for stage, tools in needs.items()
    }
    if not tb.is_file():
        eda["iverilog_tb"] = {"status": "fail", "output": "missing testbench rtl/tb_physproof_soc.v"}

    verilator = find_bin("verilator")
    if verilator:
        v_tops = (
            "tt_um_physproof_guard",
            "pp_mac61_seq",
            "pp_pmp_firewall",
            "pp_pmp_firewall8",
            "pp_custom0_dec",
            "pp_ct_mul_ctrl",
            "pp_q411_mac_tile",
            "pp_landauer_counter",
        )
        v_ok = True
        v_dt = 0.0
        v_msgs: list[str] = []
        for top in v_tops:
            rc, out, dt = run_cmd(
                [verilator, "--lint-only", "-Wall", "-Wno-UNUSEDSIGNAL", "-Wno-DECLFILENAME", "--top-module", top, str(rtl)]
            )
            v_dt += dt
            if rc != 0:
                v_ok = False
                v_msgs.append(f"[{top}] {scrub(out.strip())}")
        eda["verilator"] = {
            "status": "pass" if v_ok else "fail",
            "elapsed_s": round(v_dt, 3),
            "tops_checked": list(v_tops),
            "summary": "; ".join(v_msgs)[:400],
        }

    iverilog = find_bin("iverilog")
    vvp = find_bin("vvp")
    if iverilog and vvp and tb.is_file():
        sim_out = ROOT / "build" / "tb_physproof_soc.vvp"
        rc1, out1, dt1 = run_cmd([iverilog, "-g2005", "-I", str(ROOT / "rtl"), "-o", str(sim_out), str(rtl), str(tb)])
        if rc1 == 0:
            rc2, out2, dt2 = run_cmd([vvp, str(sim_out)])
            m_cnt = re.search(r"RTL_TB_OK:\s+All\s+(\d+)\s+Lean-generated", out2)
            tb_count = int(m_cnt.group(1)) if m_cnt else 0
            ok = rc2 == 0 and m_cnt is not None and tb_count >= EXPECTED_LEAN_TB_VECTORS
            eda["iverilog_tb"] = {
                "status": "pass" if ok else "fail",
                "elapsed_s": round(dt1 + dt2, 3),
                "vectors_checked": tb_count,
                "output": scrub(out2.strip())[:400],
            }
        else:
            eda["iverilog_tb"] = {"status": "compile_fail", "elapsed_s": dt1, "output": scrub(out1.strip())[:400]}

    yosys = find_bin("yosys")
    if yosys:
        # 1. Real Lattice ECP5 synthesis metrics for key modules via `stat -json`
        ecp5_stats: dict[str, Any] = {}
        ecp5_ok = True
        for mod in ("pp_vault_gate", "pp_pmp_lock_byte", "pp_custom0_dec", "pp_ct_mul_ctrl", "pp_q411_mac_tile", "pp_popcount8", "pp_landauer_counter", "pp_pmp_firewall", "pp_pmp_firewall8", "pp_mac61_unit", "pp_mac61_seq", "tt_um_physproof_guard"):
            stat_json = ROOT / "build" / f"yosys_ecp5_{mod}.json"
            stat_json.unlink(missing_ok=True)
            ys = f"read_verilog {rtl.as_posix()}; synth_ecp5 -top {mod}; tee -q -o {stat_json.as_posix()} stat -json"
            rc, out, dt = run_cmd([yosys, "-q", "-p", ys])
            if rc != 0 or not stat_json.is_file():
                ecp5_ok = False
                ecp5_stats[mod] = {"status": "fail", "elapsed_s": dt, "diagnostic": scrub(out.strip())[:240]}
                continue
            try:
                parsed = json.loads(stat_json.read_text(encoding="utf-8"))
                design = parsed.get("design", {})
                by_type: dict[str, int] = design.get("num_cells_by_type", {})
                total_cells = int(design.get("num_cells", sum(by_type.values())))
            finally:
                stat_json.unlink(missing_ok=True)
            lut4 = int(by_type.get("LUT4", 0))
            ccu2c = int(by_type.get("CCU2C", 0))
            ffs = sum(int(v) for k, v in by_type.items() if "FF" in k)
            mults = sum(int(v) for k, v in by_type.items() if "MULT18X18" in k)
            ecp5_stats[mod] = {
                "status": "pass",
                "elapsed_s": dt,
                "lut4": lut4,
                "ccu2c": ccu2c,
                "ff": ffs,
                "dsp_mult18": mults,
                "total_cells": total_cells,
                "cells_by_type": by_type,
            }
        eda["yosys_ecp5"] = {"status": "pass" if ecp5_ok else "fail", "modules": ecp5_stats}

        # 2. Compositional gate-level equivalence (`yosys equiv`) between RTL and synthesized gates
        # Leaf cells are checked flat; hierarchical parents treat their submodules as blackboxes
        # (compositional transitivity avoids monolithic 64-bit popcount/adder CDCL blowup).
        # A blackbox that has no line of its own here is compared nowhere: `not_compared` names it in the report.
        # That is the multiplier pp_q411_mul16, whose Lean IR has the proof `ir_q411_mul16_signed`.
        equiv_specs: list[tuple[str, list[str]]] = [
            ("pp_vault_gate", []),
            ("pp_pmp_lock_byte", []),
            ("pp_custom0_dec", []),
            ("pp_ct_mul_ctrl", []),
            ("pp_q411_mac_ctrl", []),
            ("pp_q411_mac_tile", ["pp_q411_mul16", "pp_q411_mac_ctrl"]),
            ("pp_popcount8", []),
            ("pp_landauer_counter", ["pp_popcount8"]),
            ("pp_pmp_entry", []),
            ("pp_pmp_firewall", ["pp_pmp_entry"]),
            ("pp_pmp_firewall8", ["pp_pmp_entry"]),
        ]
        compared = {mod for mod, _ in equiv_specs}
        equiv_results: dict[str, Any] = {}
        equiv_ok = True
        for mod, blackboxes in equiv_specs:
            bb_cmd = "".join(f"blackbox {b}; " for b in blackboxes)
            ys_eq = (
                f"read_verilog {rtl.as_posix()}; hierarchy -check -top {mod}; {bb_cmd}"
                f"proc; opt; design -stash gold; "
                f"read_verilog {rtl.as_posix()}; hierarchy -check -top {mod}; {bb_cmd}"
                f"synth -top {mod}; design -stash gate; "
                f"design -copy-from gold -as gold {mod}; design -copy-from gate -as gate {mod}; "
                + "".join(f"design -copy-from gold -as {b} ={b}; " for b in blackboxes)
                + "equiv_make gold gate equiv; prep -top equiv; "
                "equiv_struct; equiv_simple -undef; equiv_status -assert"
            )
            rc, out, dt = run_cmd([yosys, "-q", "-p", ys_eq], timeout=120)
            if rc != 0:
                equiv_ok = False
            equiv_results[mod] = {
                "status": "proved_equiv" if rc == 0 else "fail",
                "elapsed_s": dt,
                "compositional_submodules": blackboxes,
                "not_compared": [b for b in blackboxes if b not in compared],
                **({"diagnostic": scrub(out.strip())[:300]} if rc != 0 else {}),
            }
        eda["yosys_equiv"] = {"status": "pass" if equiv_ok else "fail", "modules": equiv_results}

    return eda


def eda_verdict(eda: dict[str, Any], require: bool) -> tuple[list[str], list[str]]:
    """Split the EDA stages that did not pass into (failed, skipped); with `require` a skip is a failure."""
    failed, skipped = [], []
    for stage, res in eda.items():
        status = res.get("status")
        if status == "pass":
            continue
        if status == "skipped" and not require:
            skipped.append(f"{stage} ({res.get('reason', 'no reason given')})")
        else:
            failed.append(f"{stage} ({status}{': ' + res['reason'] if res.get('reason') else ''})")
    return failed, skipped


def report_eda(eda: dict[str, Any], require: bool) -> tuple[list[str], list[str]]:
    for stage, res in eda.items():
        print(f"  [EDA {stage}] {res.get('status')}", flush=True)
        if res.get("status") not in ("pass", "skipped"):
            print(json.dumps(res, indent=2), flush=True)
    failed, skipped = eda_verdict(eda, require)
    if skipped:
        print(f"[5/5 EDA] SKIPPED: {'; '.join(skipped)}")
    if failed:
        print(f"[5/5 EDA] FAIL{' (--require-eda)' if require else ''}: {'; '.join(failed)}", file=sys.stderr)
    return failed, skipped


def git_state(path: pathlib.Path) -> str | None:
    """"differs" if `path` is not the version in the index, which the next commit takes. Otherwise
    "committed" if the current commit has that version too, else "staged". None if git cannot tell."""
    for state, against in (("differs", []), ("staged", ["HEAD"])):
        rc, _, _ = run_cmd(["git", "diff", "--quiet", *against, "--", str(path)], cwd=path.parent)
        if rc != 0:
            return {1: state}.get(rc)
    return "committed"


def kept_signoff(path: pathlib.Path | None) -> dict[str, Any]:
    if path is None or not path.is_file():
        return {}
    return {"sky130_librelane": json.loads(path.read_text(encoding="utf-8"))}


def emitted_rtl_error(state: str | None, publish: bool) -> str | None:
    """Why the run cannot go on with the emitted Verilog in `state` (see `git_state`), or None."""
    if state == "differs":
        return (
            "silicon/rtl/physproof_soc.v in git is not what the Lean sources emit.\n"
            "This run has written the emitted file. Look at `git diff -- silicon/rtl`, then add it to the commit\n"
            "with `git add silicon/rtl/physproof_soc.v` and run the check again. To emit it without this script:\n"
            "    cd integration && lake exe emit_soc ../silicon"
        )
    if publish and state != "committed":
        return "refusing to publish: the emitted Verilog is not the committed file"
    return None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="PhysProof-SoC v0.2 Autonomous Verification Gatekeeper")
    ap.add_argument("--out", default=str(ROOT / "build" / "soc.json"))
    ap.add_argument("--stream", action="store_true", help="Stream live events to physproof.thisness.us/?ch=live&room=soc")
    ap.add_argument("--publish", action="store_true", help="Publish build/soc.json to R2 (soc/manifest.json)")
    ap.add_argument("--endpoint", default=os.environ.get("PHYSPROOF_ENDPOINT", DEFAULT_ENDPOINT))
    ap.add_argument("--room", default="soc")
    ap.add_argument("--require-eda", action="store_true", help="Fail if an EDA stage was skipped (implied by --publish)")
    ap.add_argument("--no-eda", action="store_true", help="Leave the EDA stages out; run them with --only eda")
    ap.add_argument("--only", choices=("mutants", "eda"), help="Run a single stage and write no manifest")
    ap.add_argument("--sky130-from", type=pathlib.Path, help="Put this SKY130 sign-off, kept by sky130_needed.py, into the manifest. Ignored if there is no such file")
    args = ap.parse_args(argv)
    if args.no_eda and (args.publish or args.require_eda or args.only == "eda"):
        ap.error("--no-eda cannot be combined with --publish, --require-eda or --only eda")
    if args.only == "mutants" and args.require_eda:
        ap.error("--require-eda cannot be combined with --only mutants, which runs no EDA stage")
    if args.only and (args.publish or args.stream):
        ap.error("--only cannot be combined with --publish or --stream")
    require_eda = args.require_eda or args.publish

    sync_token = os.environ.get("PHYSPROOF_SYNC_TOKEN") or os.environ.get("SYNC_TOKEN") or ""
    live_token = os.environ.get("PHYSPROOF_LIVE_TOKEN") or os.environ.get("LIVE_INGEST_TOKEN") or ""
    do_stream = args.stream and bool(live_token)
    if args.stream and not live_token:
        print("[stream warn] --stream needs PHYSPROOF_LIVE_TOKEN; nothing is streamed", file=sys.stderr)
    if args.publish and not sync_token:
        print("ERROR: --publish needs PHYSPROOF_SYNC_TOKEN", file=sys.stderr)
        return 1
    (ROOT / "build").mkdir(parents=True, exist_ok=True)

    if args.only == "eda":
        failed, _ = report_eda(stage_linux_eda(), require_eda)
        return 1 if failed else 0

    lake = find_bin("lake", [pathlib.Path.home() / ".elan" / "bin"])
    if not lake:
        print("ERROR: `lake` not found in PATH or ~/.elan/bin", file=sys.stderr)
        return 1

    if do_stream:
        stream_event(args.endpoint, args.room, live_token, kind="status", text="[1/5 LEAN] Building PhysProofSoC v0.2 kernel proofs (Stage-3 RV64IMW + Sv39 + 8-PMP + custom-0)...")

    rc_build, out_build, dt_build = run_cmd([lake, "build"], cwd=ROOT, timeout=900)
    if rc_build != 0:
        print(out_build)
        return rc_build
    if args.only == "mutants":
        mutants = stage_mutants(lake)
        print_mutants(mutants)
        return 0 if mutants["passed"] else 1
    rc_int, out_int, dt_int = run_cmd([lake, "build"], cwd=INTEGRATION_ROOT, timeout=900)
    if rc_int != 0:
        print(out_int)
        return rc_int
    dt_build = round(dt_build + dt_int, 3)
    print(f"[1/5 LEAN BUILD] PASS ({dt_build}s)")

    axioms = stage_lean_axioms(lake)
    clean = sum(1 for t in axioms["theorems"] if t["pure_kernel"])
    print(
        f"[1b/5 AXIOMS] {'PASS' if axioms['passed'] else 'FAIL'} ({clean}/{axioms['theorem_count']} theorems "
        f"use only {', '.join(sorted(ALLOWED_AXIOMS))}; {axioms['elapsed_s']}s)"
    )
    if not axioms["passed"]:
        print(json.dumps(axioms, indent=2))
        return 1

    if do_stream:
        n_mut = len(list((ROOT / "PhysProofSoC" / "Mutants").glob("Mutant*.lean")))
        stream_event(args.endpoint, args.room, live_token, kind="tool", module="PhysProofSoC.Mutants", text=f"[2/5 MUTANTS] Running {n_mut} adversarial hardware mutants (all must fail Lean kernel)...")
    mutants = stage_mutants(lake)
    print_mutants(mutants)
    if not mutants["passed"]:
        return 1

    if do_stream:
        stream_event(args.endpoint, args.room, live_token, kind="tool", module="PhysProofSystem.EmitMain", text="[3/5 EMIT] Emitting Verilog-2005 rtl/physproof_soc.v + verified ROM & ledger manifests...")
    rc_emit, out_emit, dt_emit = run_cmd([lake, "exe", "emit_soc", str(ROOT)], cwd=INTEGRATION_ROOT)
    if rc_emit != 0:
        print(out_emit)
        return rc_emit
    rtl_path = ROOT / "rtl" / "physproof_soc.v"
    rtl_state = git_state(rtl_path)
    rtl_error = emitted_rtl_error(rtl_state, args.publish)
    state_note = {
        "committed": "equal to the committed file",
        "staged": "equal to the staged file, which is not committed yet",
        "differs": "DIFFERS from the version in git",
        None: "not compared with the committed file: git cannot tell",
    }[rtl_state]
    print(f"[3/5 EMIT RTL] {'FAIL' if rtl_error else 'PASS'} ({dt_emit}s, {rtl_path.stat().st_size} B, {state_note})")
    if rtl_error:
        print(f"ERROR: {rtl_error}", file=sys.stderr)
        return 1
    tb_vec_path = ROOT / "rtl" / "tb_vectors.vh"
    if not tb_vec_path.is_file():
        print(
            f"ERROR: missing Lean-generated testbench vector file {tb_vec_path}.\n"
            "Generate it with `cd silicon && lake exe emit_tb_vectors`.",
            file=sys.stderr,
        )
        return 1
    rc_tv, out_tv, _ = run_cmd([lake, "exe", "emit_tb_vectors", "--check", str(tb_vec_path)], cwd=ROOT)
    if rc_tv != 0:
        print(out_tv, file=sys.stderr)
        return rc_tv
    m_tv = re.search(r"PARITY OK:.*\((\d+)\s+vectors,", out_tv)
    tb_vec_count = int(m_tv.group(1)) if m_tv else -1
    if tb_vec_count != EXPECTED_LEAN_TB_VECTORS:
        print(
            f"ERROR: rtl/tb_vectors.vh parity check reported {tb_vec_count} vectors, "
            f"expected {EXPECTED_LEAN_TB_VECTORS}.\n{out_tv}",
            file=sys.stderr,
        )
        return 1

    if do_stream:
        stream_event(args.endpoint, args.room, live_token, kind="tool", module="crates/soc-wasm", text="[4/5 WASM] Testing & compiling cycle-accurate #![no_std] soc.wasm...")
    wasm_res = stage_rust_wasm()
    print(f"[4/5 SOC.WASM] {'PASS' if wasm_res.get('passed') else 'FAIL'} ({wasm_res.get('tests_passed', 0)} tests, {wasm_res.get('wasm_size_bytes', 0)} B)")
    if not wasm_res.get("passed"):
        return 1

    if do_stream:
        stream_event(args.endpoint, args.room, live_token, kind="tool", module="rtl/physproof_soc.v", text="[5/5 EDA] Running Verilator / Icarus TB / Yosys ECP5 + equiv...")
    eda_res = {} if args.no_eda else stage_linux_eda()
    eda_failed, eda_skipped = report_eda(eda_res, require_eda)
    if eda_failed:
        return 1

    roms_path = ROOT / "build" / "roms_manifest.json"
    roms_doc = json.loads(roms_path.read_text(encoding="utf-8")) if roms_path.is_file() else {"roms": {}}
    ledger_path = ROOT / "build" / "ledger.json"
    if not ledger_path.is_file():
        print("ERROR: build/ledger.json missing after `lake exe emit_soc`", file=sys.stderr)
        return 1
    ledger_doc = json.loads(ledger_path.read_text(encoding="utf-8"))
    chain_entries = ledger_doc.get("theorem_to_silicon_chain")
    if not isinstance(chain_entries, list) or len(chain_entries) == 0:
        print("ERROR: build/ledger.json missing Lean-emitted `theorem_to_silicon_chain`", file=sys.stderr)
        return 1
    git_sha = ""
    try:
        rc_sha, out_sha, _ = run_cmd(["git", "rev-parse", "HEAD"])
        if rc_sha == 0:
            git_sha = out_sha.strip()
    except Exception:
        pass

    pareto_points = []
    ecp5_mods = (eda_res.get("yosys_ecp5") or {}).get("modules") or {}
    equiv_mods = (eda_res.get("yosys_equiv") or {}).get("modules") or {}
    for mod_name, stats in ecp5_mods.items():
        if not isinstance(stats, dict) or stats.get("status") != "pass":
            continue
        pareto_points.append({
            "module": mod_name,
            "target": "Lattice ECP5 (ULX3S-85F)",
            "lut4": stats.get("lut4", 0),
            "ccu2c": stats.get("ccu2c", 0),
            "ff": stats.get("ff", 0),
            "dsp_mult18": stats.get("dsp_mult18", 0),
            "total_cells": stats.get("total_cells", 0),
            "synth_s": stats.get("elapsed_s", 0),
            "equiv_status": (equiv_mods.get(mod_name) or {}).get("status", "not_checked"),
        })

    manifest = {
        "schema": "physproof-soc-manifest/v1",
        "version": "0.2.0",
        "repo": "mischa-thisness/physproof-system",
        "head_sha": git_sha,
        "generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "lean_toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "isa_target": "RV64IMW + Zicsr + S-Mode/Sv39 + 8-Entry Locked PMP + Verified custom-0 (pp.mac61, pp.zeroize) + CE-Gated Vault + F_{2^61-1} MAC61 + Landauer CSRs",
        "lean_build": {"passed": True, "elapsed_s": dt_build},
        "axiom_audit": axioms,
        "mutant_kill_feed": mutants,
        "emitted_rtl": {
            "file": "rtl/physproof_soc.v",
            "bytes": rtl_path.stat().st_size,
            "sha256": sha256_file(rtl_path),
            "emit_elapsed_s": dt_emit,
            "matches_commit": None if rtl_state is None else rtl_state == "committed",
            "tb_vectors_file": "rtl/tb_vectors.vh",
            "tb_vectors_count": tb_vec_count,
            "tb_vectors_sha256": sha256_file(tb_vec_path),
        },
        "soc_wasm": wasm_res,
        "eda": {**eda_res, **kept_signoff(args.sky130_from)},
        "pareto_frontier": pareto_points,
        "silicon_scope_ledger": ledger_doc.get("entries", []),
        "roms": roms_doc.get("roms", {}),
        "theorem_to_silicon_chain": chain_entries,
    }

    out_path = pathlib.Path(args.out)
    out_bytes = (json.dumps(manifest, indent=2) + "\n").encode("utf-8")
    out_path.write_bytes(out_bytes)
    skip_note = f"; EDA skipped: {'; '.join(eda_skipped)}" if eda_skipped else "; EDA left out (--no-eda)" if args.no_eda else ""
    print(f"[DONE] Wrote {out_path} ({len(out_bytes)} B){skip_note}")

    if args.publish:
        ok_pub = publish_r2_file(args.endpoint, sync_token, "soc/manifest.json", out_bytes, "application/json; charset=utf-8")
        print(f"[PUBLISH] R2 soc/manifest.json: {'OK' if ok_pub else 'FAILED'}")
        wasm_path = ROOT / "crates" / "soc-wasm" / "target" / "wasm32-unknown-unknown" / "release" / "physproof_soc_wasm.wasm"
        if wasm_path.is_file():
            ok_wasm = publish_r2_file(args.endpoint, sync_token, "soc/soc.wasm", wasm_path.read_bytes(), "application/wasm")
            print(f"[PUBLISH] R2 soc/soc.wasm ({wasm_path.stat().st_size} B): {'OK' if ok_wasm else 'FAILED'}")
            ok_pub = ok_pub and ok_wasm
        if not ok_pub:
            return 1
    if do_stream:
        stream_event(
            args.endpoint,
            args.room,
            live_token,
            kind="lean",
            text=f"PhysProof-SoC v{manifest['version']} PASS: {axioms['theorem_count']}/{len(HEADLINE_THEOREMS)} kernel theorems, {mutants['killed_count']}/{mutants['total_count']} HW mutants killed, soc.wasm {wasm_res.get('wasm_size_bytes', 0)} B{skip_note}.",
            active=False,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
