#!/usr/bin/env python3
"""Lean 4 Kernel RV64GC Firmware Verification & Concrete ROM Probe Harness.

Each Phase-1 reset-vector ROM candidate and each Stage-1/2/3 locked-PMP/Sv39/IPC ROM
candidate has an expected verdict. A candidate that should pass gets a kernel proof of
its contract; a candidate that should fail gets a kernel proof of the contract's negation
(`decide +kernel`, no `sorryAx`, `Lean.ofReduceBool`, `bv_decide` or `native_decide`).
A probe that fails for any other reason is an ERROR, never a REJECTED verdict.

The script then audits the headline theorems with a live `#print axioms`, boots the five
winning ROMs in QEMU `virt` when `qemu-system-riscv64` is installed, writes
`build/lean-os.json` and optionally streams or publishes it to `physproof.thisness.us`.
A QEMU boot that did not happen is reported as `not_run`, with no UART text.

Exit status: 0 only if every verdict is the expected one, no QEMU boot failed or printed
the wrong text and, with `--publish`, everything was observed and the upload succeeded.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import queue
import re
import shutil
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import emit_roms as roms  # noqa: E402

DEFAULT_ENDPOINT = "https://physproof.thisness.us/"
USER_AGENT = "lean-os-superopt/0.6.1"
VERIFICATION_MODEL_LABEL = "Lean 4 kernel (concrete ROM probe)"
VERIFICATION_SCOPE = "concrete_single_trace"
ALLOWED_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
MAX_CANDIDATE_WORDS = 4096

_SCRUB_PATTERNS = (
    (re.compile(r"[A-Za-z]:\\Users\\[^\\\s\"'`]+", re.IGNORECASE), "<home>"),
    (re.compile(r"/Users/[A-Za-z0-9._-]+"), "<home>"),
    (re.compile(r"/home/[A-Za-z0-9._-]+"), "<home>"),
    (re.compile(r"(?i)Bearer\s+[A-Za-z0-9._\-+=/:]+"), "Bearer <redacted>"),
    (re.compile(r"\b(?:gh[pousr]|github_pat|crsr|whsec|ops|sk|tok)_[A-Za-z0-9_\-]{8,}\b"), "<token>"),
    (re.compile(r"\b[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}\b"), "<email>"),
    (
        re.compile(
            r"\b(?:10\.\d{1,3}\.\d{1,3}\.\d{1,3}"
            r"|192\.168\.\d{1,3}\.\d{1,3}"
            r"|172\.(?:1[6-9]|2\d|3[01])\.\d{1,3}\.\d{1,3}"
            r"|100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3})\b"
        ),
        "<private-ip>",
    ),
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


def validate_rv64_words(words: object) -> list[int]:
    """Strictly validate a candidate ROM as non-empty uncompressed 32-bit RV64GC words."""
    if not isinstance(words, (list, tuple)) or isinstance(words, (str, bytes)):
        raise ValueError("Candidate ROM must be a list/tuple of 32-bit unsigned integers")
    if len(words) == 0 or len(words) > MAX_CANDIDATE_WORDS:
        raise ValueError(f"Candidate ROM length {len(words)} out of range [1, {MAX_CANDIDATE_WORDS}]")
    out: list[int] = []
    for idx, w in enumerate(words):
        if isinstance(w, bool) or not isinstance(w, int):
            raise ValueError(f"Word at index {idx} is not an integer: {w!r}")
        if w < 0 or w > 0xFFFFFFFF:
            raise ValueError(f"Word at index {idx} out of uint32 range: {w:#x}")
        if (w & 0x3) != 0x3:
            raise ValueError(f"Word at index {idx} (0x{w:08x}) is compressed or invalid RV64 (bits [1:0] != 0b11)")
        out.append(w)
    return out


_SAFE_NAME_RE = re.compile(r"^[A-Za-z0-9_]+$")


def validate_candidate_name(name: str) -> str:
    if not isinstance(name, str) or not _SAFE_NAME_RE.fullmatch(name):
        raise ValueError(f"Unsafe candidate name: {name!r}")
    return name


def scrub(text: str) -> str:
    out = text
    for rx, repl in _SCRUB_PATTERNS:
        out = rx.sub(repl, out)
    return out


def find_lake() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan = pathlib.Path.home() / ".elan" / "bin" / ("lake.exe" if os.name == "nt" else "lake")
    if elan.is_file():
        return str(elan)
    return "lake"


def stream_event(
    endpoint: str,
    room: str,
    token: str,
    *,
    kind: str,
    text: str,
    module: str = "PhysProofOS.BootProof",
    active: bool = True,
) -> None:
    if not token:
        return
    parsed = urllib.parse.urlsplit(endpoint)
    q = urllib.parse.parse_qsl(parsed.query, keep_blank_values=True)
    q = [(k, v) for k, v in q if k != "room"]
    q.append(("room", room))
    url = urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, parsed.path or "/", urllib.parse.urlencode(q), ""))
    payload = {
        "session_id": "lean-os-superopt",
        "active": active,
        "active_module": module,
        "model": VERIFICATION_MODEL_LABEL,
        "verification_scope": VERIFICATION_SCOPE,
        "events": [
            {
                "kind": kind,
                "module": module,
                "model": VERIFICATION_MODEL_LABEL,
                "verification_scope": VERIFICATION_SCOPE,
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


def publish_manifest(endpoint: str, sync_token: str, manifest_bytes: bytes) -> bool:
    if not sync_token:
        print("[publish warn] Missing SYNC_TOKEN / PHYSPROOF_SYNC_TOKEN; skipped R2 upload", file=sys.stderr)
        return False
    req = urllib.request.Request(
        endpoint,
        data=manifest_bytes,
        method="PUT",
        headers={
            "Authorization": f"Bearer {sync_token}",
            "Content-Type": "application/json; charset=utf-8",
            "X-PhysProof-File": "riscv/lean-os.json",
            "User-Agent": USER_AGENT,
        },
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        body = resp.read().decode("utf-8", errors="replace")
        print(f"Published riscv/lean-os.json -> {endpoint}: {body}", flush=True)
        return True


PROVED = "PROVED"
REJECTED = "REJECTED"
ERROR = "ERROR"

METHOD_KERNEL_DECIDE = "kernel_decide"
METHOD_ROM_EQUALITY = "rom_equality"

PROBE_TIMEOUT_S = 240


@dataclass(frozen=True)
class Contract:
    """The decidable statement a candidate ROM of one mode is checked against."""

    module: str
    opens: str
    max_rec_depth: int
    prop: str


CONTRACTS: dict[str, Contract] = {
    "boot": Contract(
        "PhysProofOS.BootProof",
        "PhysProofISA.Rv64 PhysProofOS.BootProof",
        16384,
        "observe (run candRom 20 {}) = expectedBootObs",
    ),
    "isolation": Contract(
        "PhysProofOS.BootProof",
        "PhysProofISA.Rv64 PhysProofOS.BootProof",
        16384,
        "passesIsolationContract candRom = true",
    ),
    "microkernel": Contract(
        "PhysProofOS.Microkernel",
        "PhysProofISA.Rv64 PhysProofOS.BootProof PhysProofOS.Microkernel",
        32768,
        "passesMicrokernelContract candRom = true",
    ),
    "stage3": Contract(
        "PhysProofOS.Stage3Sv39Ipc",
        "PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofOS.Stage3Sv39Ipc",
        65536,
        "passesStage3Contract candRom {cycles} = true",
    ),
}

STAGE3_BASELINE_CYCLES = 353
STAGE3_SUPEROPT_CYCLES = 330

# Candidates whose ROM is a constant of the Lean library that already has a proof of the same
# contract: (ROM constant, theorem whose first conjunct is the contract). The probe proves in
# the kernel that the words of this script equal the constant and transports that theorem, so
# the statement it checks is exactly the one the full evaluation would check.
LIBRARY_PROOFS: dict[str, tuple[str, str]] = {
    "stage3_baseline": ("bootStage3BaselineRom", "stage3_baseline_boots_ok"),
    "stage3_superopt": ("bootStage3SuperoptRom", "stage3_superopt_boots_ok"),
}


@dataclass(frozen=True)
class ProbeResult:
    verdict: str
    method: str
    elapsed_ms: float
    detail: str


def candidate_statement(name: str, mode: str) -> str:
    """The Lean proposition that candidate `name` of kind `mode` has to satisfy."""
    if mode not in CONTRACTS:
        raise ValueError(f"Unsupported verification mode: {mode!r}")
    cycles = STAGE3_BASELINE_CYCLES if name == "stage3_baseline" else STAGE3_SUPEROPT_CYCLES
    return CONTRACTS[mode].prop.replace("{cycles}", str(cycles))


def build_probe_source(
    name: str, words: list[int], mode: str, expected: str, *, full: bool = False
) -> tuple[str, str, str]:
    """Return `(lean source, theorem name, method)` of the probe for one candidate."""
    safe_name = validate_candidate_name(name)
    lean_words_expr = _fmt_lean_words(validate_rv64_words(words))
    prop = candidate_statement(safe_name, mode)
    contract = CONTRACTS[mode]
    options = f"set_option maxRecDepth {contract.max_rec_depth} in\nset_option maxHeartbeats 2000000 in\n"
    method = METHOD_KERNEL_DECIDE
    if expected == REJECTED:
        theorem = "cand_rejected"
        body = f"{options}theorem {theorem} : \u00ac ({prop}) := by decide +kernel\n"
    elif expected == PROVED and safe_name in LIBRARY_PROOFS and not full:
        theorem = "cand_equiv"
        method = METHOD_ROM_EQUALITY
        rom_const, library_theorem = LIBRARY_PROOFS[safe_name]
        body = (
            f"{options}theorem cand_rom_eq : candRom = {rom_const} := by decide +kernel\n"
            f"theorem {theorem} : {prop} := cand_rom_eq \u25b8 {library_theorem}.1\n"
        )
    elif expected == PROVED:
        theorem = "cand_equiv"
        body = f"{options}theorem {theorem} : {prop} := by decide +kernel\n"
    else:
        raise ValueError(f"Unsupported expected verdict: {expected!r}")
    source = (
        f"import {contract.module}\n"
        "set_option autoImplicit false\n"
        f"open {contract.opens}\n"
        f"def candRom : List (BitVec 32) := {lean_words_expr}\n"
        f"{body}"
        f"#print axioms {theorem}\n"
    )
    return source, theorem, method


_LEAN_ERROR_RE = re.compile(r"\berror(?:\([^)\n]*\))?:")
_DECIDED_FALSE_RE = re.compile(r"Tactic `decide` proved that the proposition\s+.*?\s+is false", re.S)


def classify_probe(rc: int, out: str, theorem: str, expected: str) -> tuple[str, str]:
    """Turn one Lean run into `(verdict, detail)`; anything unexplained is an ERROR."""
    if rc == 0 and not _LEAN_ERROR_RE.search(out):
        _, axiom_errors = parse_print_axioms_output(out, [theorem])
        if axiom_errors:
            return ERROR, "; ".join(axiom_errors)
        return expected, ""
    errors = _LEAN_ERROR_RE.findall(out)
    if rc == 1 and len(errors) == 1 and _DECIDED_FALSE_RE.search(out):
        opposite = REJECTED if expected == PROVED else PROVED
        return opposite, "Lean evaluated the expected statement to false"
    first = _LEAN_ERROR_RE.search(out)
    text = out[first.start():] if first else out
    return ERROR, f"probe did not produce a verdict (lean exit {rc}): {' '.join(text.split())[:180]}"


def verify_candidate_lean(
    name: str, words: list[int], mode: str = "boot", expected: str = PROVED, *, full: bool = False
) -> ProbeResult:
    """Check one ROM candidate against its contract with the Lean 4 kernel (`lake env lean`).

    `expected` selects which statement is proved: the contract (PROVED) or its negation
    (REJECTED). The returned verdict is what Lean established, which may be the opposite.
    Only validated `uint32[]` uncompressed RV64GC words are serialized into the probe file,
    and Lean runs with all secret/token environment variables stripped.
    """
    source, theorem, method = build_probe_source(name, words, mode, expected, full=full)
    probe = ROOT / ".lake" / f"_cand_{validate_candidate_name(name)}.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text(source, encoding="utf-8")
    t0 = time.perf_counter()
    probe_rel = str(probe.relative_to(ROOT)).replace("\\", "/")
    try:
        p = subprocess.run(
            [find_lake(), "env", "lean", probe_rel],
            cwd=str(ROOT),
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=PROBE_TIMEOUT_S,
        )
        verdict, detail = classify_probe(p.returncode, scrub(p.stdout), theorem, expected)
    except subprocess.TimeoutExpired:
        verdict, detail = ERROR, f"lean did not finish within {PROBE_TIMEOUT_S} s"
    except OSError as exc:
        verdict, detail = ERROR, scrub(f"lean could not be started: {exc}")
    finally:
        probe.unlink(missing_ok=True)
    dt = round((time.perf_counter() - t0) * 1000.0, 1)
    if method == METHOD_ROM_EQUALITY and verdict != PROVED:
        # The words are not the library's ROM constant (or the shortcut broke). That says
        # nothing about the contract, so evaluate the contract itself.
        return verify_candidate_lean(name, words, mode, expected, full=True)
    return ProbeResult(verdict, method, dt, detail)


_AXIOM_LINE_RE = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    re.S,
)


def parse_print_axioms_output(text: str, expected_decls: list[str]) -> tuple[dict[str, list[str]], list[str]]:
    """Parse live Lean `#print axioms` output and reject sorryAx or non-standard axioms."""
    parsed: dict[str, list[str]] = {}
    for decl_name, raw_ax in _AXIOM_LINE_RE.findall(text):
        axs = [a.strip() for a in raw_ax.split(",") if a.strip()]
        parsed[decl_name] = axs

    errors: list[str] = []
    for decl in expected_decls:
        if decl not in parsed:
            errors.append(f"Missing live #print axioms entry for {decl}")
            continue
        bad = [a for a in parsed[decl] if a not in ALLOWED_AXIOMS]
        if bad:
            errors.append(f"Disallowed axiom(s) in {decl}: {bad}")
    return parsed, errors


def verify_security_theorems_live(
    theorems: list[dict[str, object]],
) -> tuple[list[dict[str, object]], list[str], int]:
    """Run a secret-stripped live Lean `#print axioms` audit over all `os/` + `isa/` theorems.

    Returns `(annotated_theorems, union_axioms, total_sorrys)` or raises `RuntimeError` if any
    theorem fails elaboration, depends on `sorryAx` / `Lean.ofReduceBool` / custom axioms, or is
    missing from kernel output.
    """
    os_theorems = [t for t in theorems if t.get("package", "os") == "os"]
    modules = sorted({str(t["module"]) for t in os_theorems})
    decls = [f"{t['module']}.{t['name']}" for t in os_theorems]

    lines = [f"import {m}" for m in modules] + [f"#print axioms {d}" for d in decls]
    probe = ROOT / ".lake" / "_live_axioms_audit.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
    try:
        probe_rel = str(probe.relative_to(ROOT)).replace("\\", "/")
        p = subprocess.run(
            [find_lake(), "env", "lean", probe_rel],
            cwd=str(ROOT),
            env=sanitized_subprocess_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=240,
        )
        out = scrub(p.stdout)
    finally:
        try:
            probe.unlink()
        except OSError:
            pass

    if p.returncode != 0:
        raise RuntimeError(f"Live Lean #print axioms audit failed (exit {p.returncode}): {out[:400]}")

    parsed, errors = parse_print_axioms_output(out, decls)
    if errors:
        raise RuntimeError("Live Lean #print axioms gate rejected report: " + "; ".join(errors))

    union_axioms: set[str] = set()
    annotated: list[dict[str, object]] = []
    for t in theorems:
        entry = dict(t)
        if entry.get("package", "os") == "os":
            fqn = f"{entry['module']}.{entry['name']}"
            live_axs = sorted(parsed[fqn])
            entry["axioms"] = live_axs
            entry["sorrys"] = 0
            entry["verified_live"] = True
            union_axioms.update(live_axs)
        else:
            entry["verified_live"] = False
        annotated.append(entry)
    return annotated, sorted(union_axioms), 0


QEMU_BINARY = "qemu-system-riscv64"
QEMU_TIMEOUT_S = 10.0
QEMU_SETTLE_S = 0.25


def run_qemu_elf(elf_path: pathlib.Path, expected_uart: str) -> dict[str, object]:
    """Boot one ELF in QEMU `virt` and report what the UART actually printed.

    `status` is `observed` (QEMU ran and printed something), `not_run` (QEMU is not
    installed) or `error` (QEMU could not be started, or printed nothing). `uart` is the
    captured text and is None unless the status is `observed`. `expected_uart` is only
    used to stop waiting early and to fill `matches`; it is never reported as output.
    """
    result: dict[str, object] = {
        "status": "not_run",
        "uart": None,
        "expected_uart": expected_uart,
        "matches": False,
        "detail": "",
    }
    qemu = shutil.which(QEMU_BINARY)
    if not qemu:
        result["detail"] = f"{QEMU_BINARY} not found in PATH"
        return result
    cmd = [
        qemu,
        "-machine", "virt", "-bios", "none", "-nographic",
        "-monitor", "none", "-serial", "stdio",
        "-kernel", str(elf_path),
    ]
    result["status"] = "error"
    if not elf_path.is_file():
        result["detail"] = f"{elf_path.name} does not exist"
        return result
    try:
        proc = subprocess.Popen(
            cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            env=sanitized_subprocess_env(),
        )
    except OSError as exc:
        result["detail"] = scrub(f"{QEMU_BINARY} could not be started: {exc}")
        return result

    # The ROMs end in WFI, so QEMU does not exit by itself: read until the expected text has
    # arrived (plus a short wait for anything printed after it) or the time limit is reached.
    chunks: queue.Queue[bytes] = queue.Queue()

    def pump(stream) -> None:
        while chunk := os.read(stream.fileno(), 4096):
            chunks.put(chunk)
        chunks.put(b"")

    reader = threading.Thread(target=pump, args=(proc.stdout,), daemon=True)
    reader.start()
    raw = bytearray()
    want = expected_uart.encode("utf-8")
    deadline = time.monotonic() + QEMU_TIMEOUT_S
    try:
        while (left := deadline - time.monotonic()) > 0:
            try:
                chunk = chunks.get(timeout=left)
            except queue.Empty:
                break
            if not chunk:
                break
            raw += chunk
            if want in raw.replace(b"\r", b""):
                deadline = min(deadline, time.monotonic() + QEMU_SETTLE_S)
    finally:
        exited = proc.poll()
        proc.kill()
        proc.wait()
        reader.join(timeout=5)
        if not reader.is_alive():
            proc.stdout.close()

    uart = raw.decode("utf-8", errors="replace").replace("\r", "")
    if not uart:
        result["detail"] = (
            f"no UART output within {QEMU_TIMEOUT_S:g} s"
            if exited is None
            else f"QEMU exited with status {exited} and no UART output"
        )
        return result
    result.update(status="observed", uart=uart, matches=uart == expected_uart)
    if not result["matches"]:
        result["detail"] = scrub(f"UART printed {uart[:80]!r}, expected {expected_uart!r}")
    return result


def _fmt_lean_words(words: list[int]) -> str:
    validated = validate_rv64_words(words)
    return "[" + ", ".join(f"0x{w:08x}#32" for w in validated) + "]"


def build_phase1_mutants() -> tuple[list[int], list[int]]:
    """Construct Phase-1 concrete boot ROM mutants as pure uint32[] word arrays."""
    # Mutant 1: Aggressive elimination of CSR_PMPCFG0 write (index 2)
    cand1 = list(roms.SUPEROPT_WORDS)
    del cand1[2]

    # Mutant 2: Immediate mutation ('K' 0x4B -> 'J' 0x4A at index 6)
    cand2 = list(roms.SUPEROPT_WORDS)
    cand2[6] = roms.enc_addi(roms.A1, roms.X0, 0x04A)

    return cand1, cand2


def build_stage1_mutants() -> tuple[list[int], list[int], list[int]]:
    """Construct realistic defective Stage-1 superopt mutants for real Lean 4 kernel rejection."""
    # Mutant 3: Drop L=1 lock bits on PMP2 & PMP3 (pmpcfg0 = 0x1B1D_1818 instead of 0x9B9D_1818)
    # 0x1B1D_1818 >> 1 = 0x0D8E_8C0C = 0x0D8E_9000 - 0x3F4 (-1012)
    cand3 = list(roms.ISOLATION_SUPEROPT_WORDS)
    cand3[17] = roms.enc_lui(roms.T0, 0x0D8E9)

    # Mutant 4: Leak Secret Vault (PMP1) read permission to U-mode (cfg1 = 0x19 instead of 0x18)
    # pmpcfg0 = 0x9B9D_1918 -> 0x9B9D_1918 >> 1 = 0x4DCE_8C8C = 0x4DCE_9000 - 0x374 (-884)
    cand4 = list(roms.ISOLATION_SUPEROPT_WORDS)
    cand4[18] = roms.enc_addi(roms.T0, roms.T0, -884)

    # Mutant 5: Skip pre-mret GPR scrubbing (drops 2 scrub insns at indices 22, 23 and shifts mtvec
    # offset 0x50 -> 0x48 so trap handler STILL executes and prints "PMP_OK\n", while secret canary
    # 0xA5 leaks into U-mode in register t1!)
    cand5 = list(roms.ISOLATION_SUPEROPT_WORDS)
    cand5[6] = roms.enc_addi(roms.T0, roms.T0, 0x048)
    del cand5[22:24]

    return cand3, cand4, cand5


def build_stage2_mutants() -> tuple[list[int], list[int], list[int]]:
    """Construct realistic defective Stage-2 microkernel superopt mutants for real Lean 4 kernel rejection."""
    nop = roms.enc_addi(roms.X0, roms.X0, 0)

    # Mutant 6: Skip t1 scratch scrub after SYS_OTP_SEAL (index 58 @ PC 0xE8).
    # Prints "SYS_OK\n" and traps mcause=5, yet leaks Vault OTP key 0x5A back into U-mode register t1!
    cand6 = list(roms.MICROKERNEL_SUPEROPT_WORDS)
    cand6[58] = nop

    # Mutant 7: Skip Vault OTP key zeroization on SYS_OTP_SEAL (index 55 @ PC 0xDC).
    # Prints "SYS_OK\n" with clean regs, yet leaves consumed OTP key 0x5A unzeroized in Vault DRAM!
    cand7 = list(roms.MICROKERNEL_SUPEROPT_WORDS)
    cand7[55] = nop

    # Mutant 8: Drop hardware L=1 lock bits on Stage-2 PMP2/PMP3 (index 21 @ PC 0x54: 0x1B1D_1818).
    cand8 = list(roms.MICROKERNEL_SUPEROPT_WORDS)
    cand8[21] = roms.enc_lui(roms.T0, 0x0D8E9)

    return cand6, cand7, cand8


def build_stage3_mutants() -> tuple[list[int], list[int], list[int]]:
    """Construct realistic defective Stage-3 Sv39+IPC superopt mutants for Lean 4 kernel rejection."""
    nop = roms.enc_addi(roms.X0, roms.X0, 0)

    # Mutant 9: Drop hardware L=1 lock bit on pmp6 Sv39 page-table arena (0x99 -> 0x19 at index 65).
    cand9 = list(roms.STAGE3_SUPEROPT_WORDS)
    assert cand9[65] == 0x0099A337
    cand9[65] = roms.enc_lui(6, 0x0019A)

    # Mutant 10: Skip t3 GPR scrub before entering Domain A (index 80 -> nop).
    cand10 = list(roms.STAGE3_SUPEROPT_WORDS)
    assert cand10[80] == 0x00000E13
    cand10[80] = nop

    # Mutant 11: Replace RV64M mulhu with nop in F_{2^61-1} Wegman-Carter MAC kernel (index 201).
    cand11 = list(roms.STAGE3_SUPEROPT_WORDS)
    assert cand11[201] == 0x03EE33B3
    cand11[201] = nop

    return cand9, cand10, cand11


SECURITY_THEOREMS = [
    {
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "name": "stage3_superopt_boots_ok",
        "property": "214-insn Stage-3 superopt ROM (-27.9% size, -6.5% cyc): live 3-level Sv39 (23 walks, ASID 1->2), 7-entry PMP (RO PT arena), RV64M F_{2^61-1} Wegman-Carter IPC MAC + 1-bit tamper rejection, cross-domain Page Fault (mcause=13) + Vault PMP trap (mcause=5) -> IPC_MAC_REJ_MMU_OK",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_stage3_sv39_opt",
    },
    {
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "name": "stage3_booted_pmp_blocks_adversarial_vault_pte",
        "property": "Stage-3 Defense-in-Depth: even with a live adversarial Sv39 PTE mapping VA 0x1000 -> PA 0x8000_1000 in Domain B, hardware-locked PMP1 blocks Secret Vault access (mcause=5) while unmapped Domain A VA 0x3000 traps Sv39 (mcause=13)",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_stage3_vault_pmp",
    },
    {
        "module": "PhysProofOS.P61Rv64Mac",
        "name": "wcMac61Routine_universal_unique_key",
        "property": "Constant-time branchless RV64M F_{2^61-1} Wegman-Carter MAC (21 insns / 84 B): exact 1/(2^61-1) forgery bound & unconditional 1-bit tamper rejection lifted directly to bare-metal RV64GC machine words",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_p61_rv64_mac",
    },
    {
        "module": "PhysProofOS.RustcValidation",
        "name": "rustc_stage1_contract_end_to_end",
        "property": "Three functions as compiled by rustc 1.100.0 (riscv64gc-unknown-none-elf), run in the Lean model on the Stage-1 inputs: they compute the expected locked PMP configuration byte and four PMP addresses, and the compiled W^X and lock check accepts that configuration",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_rustc_validation",
    },
    {
        "module": "PhysProofOS.Microkernel",
        "name": "roundtrip_ecall_noninterference",
        "property": "Stage-2 round-trip U -> ecall -> M -> mret -> U noninterference of the ECALL model for arbitrary U-mode programs and step counts: user mode learns only the capability mask and, if it calls SYS_OTP_SEAL, the pad byte",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_roundtrip_ni",
    },
    {
        "module": "PhysProofOS.Microkernel",
        "name": "microkernel_superopt_boots_ok",
        "property": "75-insn Stage-2 superopt microkernel (-23.5% size, -16.6% cyc): SYS_OTP_SEAL zeroizes Vault key, 3x SYS_UART_PUTC, 5/5 M->U scrubs, traps Vault read (mcause=5), emits SYS_OK",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_microkernel_opt",
    },
    {
        "module": "PhysProofOS.Microkernel",
        "name": "two_domain_ipc_isolation",
        "property": "In an abstract two-domain scheduler, a context switch clears all registers, and Domain A changes nothing of Domain B without CAP_IPC_SEND. This is not about a ROM",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
    {
        "module": "PhysProofOS.SecurityProof",
        "name": "sv39_vault_unmapped_pmp_layered",
        "property": "Defense-in-depth: Stage-1 locked PMP blocks M-mode Secret Vault & ROM even under arbitrary adversarial S-mode Sv39 page tables",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_sv39_pmp",
    },
    {
        "module": "PhysProofISA.Sv39Mmu",
        "name": "sv39_wx_enforced",
        "property": "Below M-mode with Sv39 on: if no page-table entry is both writable and executable, no virtual address translates for both a write and a fetch",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
    {
        "module": "PhysProofISA.ItsCrypto",
        "name": "wcPolyMac61_forgery_keys_le",
        "property": "Multi-block Wegman-Carter polynomial forgery bound over prime field F_{2^61-1}: at most d colliding keys for any distinct d-block messages (<= d/(2^61-1))",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_wc_poly_bound",
    },
    {
        "module": "PhysProofISA.ItsCrypto",
        "name": "wcPolyMacLen61_forgery_keys_le",
        "property": "Length-padded variable-length Wegman-Carter MAC bound over F_{2^61-1}: <= (max(d1,d2)+1)/(2^61-1) against unbounded P=NP/P=BQP adversaries",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
    {
        "module": "PhysProofISA.ItsCrypto",
        "name": "wcMac61_universal_unique_key",
        "property": "Wegman-Carter strongly universal_2 unique-key theorem over F_{2^61-1} (exact 1/(2^61-1) unconditional forgery bound)",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_wc_mac61",
    },
    {
        "module": "PhysProofISA.ItsCrypto",
        "name": "p61_prime",
        "property": "Self-contained zero-Mathlib kernel Pocklington primality certificate for Mersenne prime P61 = 2^61 - 1",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_p61_prime",
    },
    {
        "module": "PhysProofOS.SecurityProof",
        "name": "umode_secret_noninterference",
        "property": "P=NP & P=BQP invariant information-theoretic noninterference across arbitrary U-mode programs and step counts",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_noninterference",
    },
    {
        "module": "PhysProofOS.SecurityProof",
        "name": "locked_pmp_immutable",
        "property": "Hardware-locked PMP2/PMP3 (L=1) ignore all M-mode and U-mode CSR writes until reset",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
    {
        "module": "PhysProofOS.SecurityProof",
        "name": "wx_enforced_umode",
        "property": "Hardware-locked W^X prevents U-mode fetch from Data Sandbox and store to Code Sandbox",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
    {
        "module": "PhysProofOS.BootProof",
        "name": "isolation_superopt_traps_and_boots_ok",
        "property": "44-insn Stage-1 superopt ROM (-24.1% size, -23.7% cyc) scrubs all 32 GPRs, locks 4-entry PMP, traps Vault read (mcause=5), emits PMP_OK",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
        "proof_key": "leanos_isolation_opt",
    },
    {
        "module": "PhysProofOS.FirmwareRefinement",
        "package": "os-aeneas",
        "name": "rust_wc_mac_block_refines_wcMac61",
        "property": "Charon+Aeneas Rust->Lean refinement: wc_mac_block of the #![no_std] firmware/src/lib.rs never panics and returns the same tag as the Lean function wcMac61 on the inputs modulo 2^61-1, for all 64-bit keys and messages (verified in isolated os-aeneas CI job)",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
]


@dataclass(frozen=True)
class Candidate:
    name: str
    mode: str
    words: list[int]
    expected: str
    description: str


def build_candidates() -> list[Candidate]:
    """All ROM candidates with the verdict each one must get."""
    cand1, cand2 = build_phase1_mutants()
    cand3, cand4, cand5 = build_stage1_mutants()
    cand6, cand7, cand8 = build_stage2_mutants()
    cand9, cand10, cand11 = build_stage3_mutants()
    return [
        Candidate(
            "baseline_flag_chain",
            "boot",
            list(roms.BASELINE_WORDS),
            PROVED,
            "Phase 1: Direct lowering of firmware/src/lib.rs encode_pmp_cfg (ADDI/ORI/CSRRW chain + UART OK)",
        ),
        Candidate(
            "cand1_drop_pmp_cfg",
            "boot",
            cand1,
            REJECTED,
            "Phase 1 mutant: Aggressive elimination of CSR_PMPCFG0 write",
        ),
        Candidate(
            "cand2_wrong_uart_char",
            "boot",
            cand2,
            REJECTED,
            "Phase 1 mutant: Immediate mutation ('K' 0x4B -> 'J' 0x4A)",
        ),
        Candidate(
            "superopt_csrrwi_warl",
            "boot",
            list(roms.SUPEROPT_WORDS),
            PROVED,
            "Phase 1 winner: Zicsr CSRRWI 5->1 PMP fusion + 54-bit WARL NAPOT write (-29.4% size, -31.25% cycles)",
        ),
        Candidate(
            "isolation_baseline",
            "isolation",
            list(roms.ISOLATION_BASELINE_WORDS),
            PROVED,
            "Stage 1 baseline: 4-entry PMP (0x9B9D1818) + 5-GPR scrub + U-mode vault attack trap (mcause=5) -> PMP_OK",
        ),
        Candidate(
            "cand3_drop_pmp_lock",
            "isolation",
            cand3,
            REJECTED,
            "Stage 1 mutant: Drops hardware L=1 lock bits on U-mode PMP2/PMP3 (pmpcfg0=0x1B1D1818)",
        ),
        Candidate(
            "cand4_leak_vault_to_umode",
            "isolation",
            cand4,
            REJECTED,
            "Stage 1 mutant: Grants U-mode Read on PMP1 Secret Vault (cfg1=0x19 -> vault canary exfiltrated without trap)",
        ),
        Candidate(
            "cand5_skip_reg_scrub",
            "isolation",
            cand5,
            REJECTED,
            "Stage 1 mutant: Skips pre-mret GPR scrub (prints PMP_OK but leaks secret canary 0xA5 in t1 to U-mode)",
        ),
        Candidate(
            "isolation_superopt",
            "isolation",
            list(roms.ISOLATION_SUPEROPT_WORDS),
            PROVED,
            "Stage 1 winner: Shared +0x400 pmpaddr + half-shift pmpcfg0 + CSRRC MPP reuse + 2-reg scrub (-24.1% size, -23.7% cycles)",
        ),
        Candidate(
            "microkernel_baseline",
            "microkernel",
            list(roms.MICROKERNEL_BASELINE_WORDS),
            PROVED,
            "Stage 2 baseline: Capability ECALL microkernel (SYS_OTP_SEAL + zeroize + 3x SYS_UART_PUTC + 5/5 scrubs + Vault trap) -> SYS_OK",
        ),
        Candidate(
            "cand6_skip_ecall_scrub",
            "microkernel",
            cand6,
            REJECTED,
            "Stage 2 mutant: Drops t1 scratch scrub after SYS_OTP_SEAL (prints SYS_OK but leaks Vault OTP key 0x5A into U-mode t1)",
        ),
        Candidate(
            "cand7_skip_otp_zeroize",
            "microkernel",
            cand7,
            REJECTED,
            "Stage 2 mutant: Omits Vault OTP slot zeroization after SYS_OTP_SEAL (leaves consumed key 0x5A in DRAM -> breaks forward secrecy)",
        ),
        Candidate(
            "cand8_drop_stage2_pmp_lock",
            "microkernel",
            cand8,
            REJECTED,
            "Stage 2 mutant: Drops hardware L=1 lock bits on Stage-2 PMP2/PMP3 (pmpcfg0=0x1B1D1818)",
        ),
        Candidate(
            "microkernel_superopt",
            "microkernel",
            list(roms.MICROKERNEL_SUPEROPT_WORDS),
            PROVED,
            "Stage 2 winner: Shared vault ptr + 2-reg syscall handler + PC-relative AUIPC offsets + shared mret epilogue (-23.5% size, -16.6% cycles)",
        ),
        Candidate(
            "stage3_baseline",
            "stage3",
            list(roms.STAGE3_BASELINE_WORDS),
            PROVED,
            "Stage 3 baseline: 3-level Sv39 (23 walks, ASID 1->2) + 7-entry PMP + RV64M F_{2^61-1} Wegman-Carter IPC MAC + cross-domain PF (mcause=13) + Vault PMP trap (mcause=5) -> IPC_MAC_REJ_MMU_OK",
        ),
        Candidate(
            "cand9_drop_pmp6_lock",
            "stage3",
            cand9,
            REJECTED,
            "Stage 3 mutant: Drops hardware L=1 lock bit on PMP6 Sv39 page-table arena (0x99 -> 0x19, allowing post-boot page-table tampering)",
        ),
        Candidate(
            "cand10_skip_stage3_scrub",
            "stage3",
            cand10,
            REJECTED,
            "Stage 3 mutant: Omits t3 GPR scrub prior to Domain A Sv39 entry (leaks M-mode page-table state into U-mode)",
        ),
        Candidate(
            "cand11_corrupt_p61_mulhu",
            "stage3",
            cand11,
            REJECTED,
            "Stage 3 mutant: Eliminates RV64M mulhu high-product fold in F_{2^61-1} Wegman-Carter MAC kernel (produces wrong MAC tag)",
        ),
        Candidate(
            "stage3_superopt",
            "stage3",
            list(roms.STAGE3_SUPEROPT_WORDS),
            PROVED,
            "Stage 3 winner: Shared wc_mac61 subroutine + fused PTE/PMP stepping + 4-byte packed UART emits (-27.9% size, -6.5% cycles, 330 vs 353 cyc)",
        ),
    ]


def boot_winning_roms() -> dict[str, dict[str, object]]:
    """Boot the five winning ROMs; keys are the `lean-os.json` UART fields."""
    return {
        "qemu_uart": run_qemu_elf(ROOT / "build" / "boot_superopt.elf", "OK\n"),
        "qemu_isolation_uart": run_qemu_elf(ROOT / "build" / "boot_isolation_superopt.elf", "PMP_OK\n"),
        "qemu_microkernel_uart": run_qemu_elf(ROOT / "build" / "boot_microkernel_superopt.elf", "SYS_OK\n"),
        "qemu_stage3_uart": run_qemu_elf(ROOT / "build" / "boot_stage3_superopt.elf", "IPC_MAC_REJ_MMU_OK\n"),
        "qemu_pcc_wire_gate_uart": run_qemu_elf(ROOT / "build" / "boot_pcc_wire_gate.elf", "PCC_REJ_GATE_OK\n"),
    }


def collect_problems(
    trace: list[dict[str, object]], qemu: dict[str, dict[str, object]], *, require_qemu: bool
) -> list[str]:
    """Everything that makes this run a failure, as one line each."""
    problems = [
        f"{t['candidate']}: expected {t['expected']}, got {t['verdict']}"
        for t in trace
        if t["verdict"] != t["expected"]
    ]
    for field, boot in qemu.items():
        if boot["status"] == "not_run":
            if require_qemu:
                problems.append(f"{field}: QEMU boot not run ({boot['detail']})")
        elif boot["status"] != "observed" or not boot["matches"]:
            problems.append(f"{field}: {boot['detail']}")
    return problems


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Lean 4 kernel RV64GC concrete ROM probe & attestation runner")
    parser.add_argument("--out", type=pathlib.Path, default=ROOT / "build" / "lean-os.json")
    parser.add_argument("--endpoint", default=os.environ.get("PHYSPROOF_SYNC_URL", DEFAULT_ENDPOINT))
    parser.add_argument("--room", default="lean-os", help="LiveTraceRoom room on physproof-live (default: lean-os)")
    parser.add_argument("--stream", action="store_true", help="Stream candidate proofs & QEMU verdicts live to physproof.thisness.us")
    parser.add_argument("--publish", action="store_true", help="PUT build/lean-os.json to R2 (riscv/lean-os.json) on physproof.thisness.us; refused unless every verdict, axiom audit and QEMU boot was observed and correct")
    parser.add_argument("--require-qemu", action="store_true", help="Fail if a QEMU boot could not be run (implied by --publish)")
    parser.add_argument("--full", action="store_true", help="Evaluate the winning Stage-3 ROMs in full instead of reusing the library proofs for the same ROM constants")
    args = parser.parse_args(argv)

    live_token = (
        os.environ.get("PHYSPROOF_LIVE_TOKEN")
        or os.environ.get("LIVE_INGEST_TOKEN")
        or ""
    ).strip()
    sync_token = (
        os.environ.get("PHYSPROOF_SYNC_TOKEN")
        or os.environ.get("SYNC_TOKEN")
        or ""
    ).strip()

    candidates = build_candidates()

    if args.stream and live_token:
        stream_event(
            args.endpoint,
            args.room,
            live_token,
            kind="status",
            text=f"Starting lean-os autonomous verification & superoptimization loop ({len(candidates)} Phase-1 + Stage-1 + Stage-2 + Stage-3 RV64GC ROM candidates)",
            active=True,
        )

    # Lean needs up to 2.7 GB for a candidate, so three at a time fit into the 16 GB of a CI machine. `map` keeps the order.
    trace: list[dict[str, object]] = []
    pool = ThreadPoolExecutor(3)
    results = pool.map(lambda c: verify_candidate_lean(c.name, c.words, c.mode, c.expected, full=args.full), candidates)
    for cand, result in zip(candidates, results, strict=True):
        insns, nbytes = len(cand.words), len(cand.words) * 4
        as_expected = result.verdict == cand.expected
        if result.verdict == PROVED:
            msg = f"{cand.description} [{result.elapsed_ms}ms]"
        elif result.verdict == REJECTED:
            msg = f"{cand.description} -> contract refuted by the Lean kernel [{result.elapsed_ms}ms]"
        else:
            msg = f"{cand.description} -> {result.detail} [{result.elapsed_ms}ms]"
        line = f"[{result.verdict}] {cand.name} ({insns} insns, {nbytes} B): {msg}"
        if not as_expected:
            line += f" -- MISMATCH, expected {cand.expected}"
        print(line, flush=True)
        if args.stream and live_token:
            stream_event(
                args.endpoint,
                args.room,
                live_token,
                kind="lean" if result.verdict == PROVED else "status",
                text=line,
                module=CONTRACTS[cand.mode].module,
                active=True,
            )
        trace.append({
            "candidate": cand.name,
            "stage": {"boot": "phase1", "isolation": "stage1", "microkernel": "stage2", "stage3": "stage3"}[cand.mode],
            "verdict": result.verdict,
            "expected": cand.expected,
            "method": result.method,
            "verification_scope": VERIFICATION_SCOPE,
            "insns": insns,
            "bytes": nbytes,
            "verify_ms": result.elapsed_ms,
            "detail": msg,
        })
    pool.shutdown()

    # Live kernel #print axioms audit (hard-blocks --publish on any sorryAx or non-standard axiom)
    verified_theorems, live_axioms, live_sorrys = verify_security_theorems_live(SECURITY_THEOREMS)
    print(
        f"[AXIOMS] Live Lean kernel audit PASSED ({len([t for t in verified_theorems if t.get('verified_live')])} OS/ISA theorems, "
        f"axioms={live_axioms}, sorrys={live_sorrys})",
        flush=True,
    )

    roms.main()
    qemu = boot_winning_roms()
    for field, boot in qemu.items():
        shown = repr(boot["uart"]) if boot["status"] == "observed" else boot["detail"]
        print(f"[QEMU {boot['status']}] {field}: {shown}", flush=True)

    stage1_pmpaddrs = ["0x200001ff", "0x200005ff", "0x200009ff", "0x20000dff"]
    stage3_pmpaddrs = [
        "0x200001ff", "0x200005ff", "0x200009ff", "0x20000dff",
        "0x200011ff", "0x200015ff", "0x20002fff", "0x00000000",
    ]
    report = {
        "schema": "lean-os-v1",
        "stage": 3,
        "repo": "mischa-thisness/physproof-system",
        "lean_version": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().replace("leanprover/lean4:", ""),
        "verification_model": VERIFICATION_MODEL_LABEL,
        "verification_scope": VERIFICATION_SCOPE,
        "axioms": live_axioms,
        "sorrys": live_sorrys,
        "axioms_verified_live": True,
        # Captured UART text, or null when the boot was not observed (see "qemu_boots").
        **{field: boot["uart"] for field, boot in qemu.items()},
        "qemu_boots": qemu,
        "roms": {
            "baseline": {
                "insns": len(roms.BASELINE_WORDS),
                "bytes": len(roms.BASELINE_WORDS) * 4,
                "cycles_to_wfi": 16,
                "words": [f"0x{w:08x}" for w in roms.BASELINE_WORDS],
            },
            "superopt": {
                "insns": len(roms.SUPEROPT_WORDS),
                "bytes": len(roms.SUPEROPT_WORDS) * 4,
                "cycles_to_wfi": 11,
                "words": [f"0x{w:08x}" for w in roms.SUPEROPT_WORDS],
            },
            "isolation": {
                "insns": len(roms.ISOLATION_BASELINE_WORDS),
                "bytes": len(roms.ISOLATION_BASELINE_WORDS) * 4,
                "cycles_to_wfi": 59,
                "words": [f"0x{w:08x}" for w in roms.ISOLATION_BASELINE_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.UMODE_ATTACK_WORDS],
                "expected_uart": "PMP_OK\n",
                "expected_mcause": 5,
                "expected_mtval": "0x80001000",
                "expected_pmpcfg0": "0x000000009b9d1818",
                "expected_pmpaddrs": stage1_pmpaddrs,
            },
            "isolation_superopt": {
                "insns": len(roms.ISOLATION_SUPEROPT_WORDS),
                "bytes": len(roms.ISOLATION_SUPEROPT_WORDS) * 4,
                "cycles_to_wfi": 45,
                "words": [f"0x{w:08x}" for w in roms.ISOLATION_SUPEROPT_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.UMODE_ATTACK_WORDS],
                "expected_uart": "PMP_OK\n",
                "expected_mcause": 5,
                "expected_mtval": "0x80001000",
                "expected_pmpcfg0": "0x000000009b9d1818",
                "expected_pmpaddrs": stage1_pmpaddrs,
            },
            "microkernel": {
                "insns": len(roms.MICROKERNEL_BASELINE_WORDS),
                "bytes": len(roms.MICROKERNEL_BASELINE_WORDS) * 4,
                "cycles_to_wfi": 157,
                "words": [f"0x{w:08x}" for w in roms.MICROKERNEL_BASELINE_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.UMODE_MICROKERNEL_WORDS],
                "expected_uart": "SYS_OK\n",
                "expected_mcause": 5,
                "expected_mtval": "0x80001000",
                "expected_pmpcfg0": "0x000000009b9d1818",
                "expected_pmpaddrs": stage1_pmpaddrs,
            },
            "microkernel_superopt": {
                "insns": len(roms.MICROKERNEL_SUPEROPT_WORDS),
                "bytes": len(roms.MICROKERNEL_SUPEROPT_WORDS) * 4,
                "cycles_to_wfi": 131,
                "words": [f"0x{w:08x}" for w in roms.MICROKERNEL_SUPEROPT_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.UMODE_MICROKERNEL_WORDS],
                "expected_uart": "SYS_OK\n",
                "expected_mcause": 5,
                "expected_mtval": "0x80001000",
                "expected_pmpcfg0": "0x000000009b9d1818",
                "expected_pmpaddrs": stage1_pmpaddrs,
            },
            "stage3_baseline": {
                "insns": len(roms.STAGE3_BASELINE_WORDS),
                "bytes": len(roms.STAGE3_BASELINE_WORDS) * 4,
                "cycles_to_wfi": 353,
                "words": [f"0x{w:08x}" for w in roms.STAGE3_BASELINE_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.DOMA_STAGE3_WORDS],
                "domain_b_offset": hex(roms.DOMB_OFFSET),
                "domain_b_words": [f"0x{w:08x}" for w in roms.DOMB_STAGE3_WORDS],
                "expected_uart": "IPC_MAC_REJ_MMU_OK\n",
                "expected_mcause": 5,
                "expected_mtval": "0x00001000",
                "expected_satp": "0x800020000008000b",
                "expected_mmu_walks": 23,
                "expected_pmpcfg0": "0x00999b9d9b9d1818",
                "expected_pmpaddrs": stage3_pmpaddrs,
            },
            "stage3_superopt": {
                "insns": len(roms.STAGE3_SUPEROPT_WORDS),
                "bytes": len(roms.STAGE3_SUPEROPT_WORDS) * 4,
                "cycles_to_wfi": 330,
                "words": [f"0x{w:08x}" for w in roms.STAGE3_SUPEROPT_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.DOMA_STAGE3_WORDS],
                "domain_b_offset": hex(roms.DOMB_OFFSET),
                "domain_b_words": [f"0x{w:08x}" for w in roms.DOMB_STAGE3_WORDS],
                "expected_uart": "IPC_MAC_REJ_MMU_OK\n",
                "expected_mcause": 5,
                "expected_mtval": "0x00001000",
                "expected_satp": "0x800020000008000b",
                "expected_mmu_walks": 23,
                "expected_pmpcfg0": "0x00999b9d9b9d1818",
                "expected_pmpaddrs": stage3_pmpaddrs,
            },
            "pcc_wire_gate": {
                "insns": len(roms.PCC_WIRE_GATE_WORDS),
                "bytes": len(roms.PCC_WIRE_GATE_WORDS) * 4,
                "cycles_to_wfi": 203,
                "words": [f"0x{w:08x}" for w in roms.PCC_WIRE_GATE_WORDS],
                "umode_offset": hex(roms.UMODE_OFFSET),
                "umode_words": [f"0x{w:08x}" for w in roms.UMODE_PCC_WIRE_WORDS],
                "expected_uart": "PCC_REJ_GATE_OK\n",
                "expected_mcause": 8,
                "expected_pmpcfg0": "0x000000009b9d1818",
                "expected_pmpaddrs": stage1_pmpaddrs,
            },
        },
        "security_theorems": verified_theorems,
        "superopt_trace": trace,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    raw_json = json.dumps(report, indent=2) + "\n"
    args.out.write_text(raw_json, encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)

    problems = collect_problems(trace, qemu, require_qemu=args.require_qemu or args.publish)
    published = False
    if args.publish and problems:
        print("Refusing --publish: not everything was observed and as expected", file=sys.stderr)
    elif args.publish:
        published = publish_manifest(args.endpoint, sync_token, raw_json.encode("utf-8"))
        if not published:
            problems.append("--publish was requested but nothing was uploaded")

    n_ok = sum(1 for t in trace if t["verdict"] == t["expected"])
    n_boots = sum(1 for boot in qemu.values() if boot["status"] == "observed" and boot["matches"])
    n_skipped = sum(1 for boot in qemu.values() if boot["status"] == "not_run")
    summary = (
        f"{n_ok}/{len(trace)} candidate verdicts as expected, {n_boots}/{len(qemu)} QEMU boots observed"
        + (f", {n_skipped} NOT RUN" if n_skipped else "")
    )
    if args.stream and live_token:
        text = f"Stage-3 superopt run FAILED: {summary}; " + "; ".join(problems)
        if not problems:
            text = (
                f"Stage-3 superopt complete: Phase 1 {len(roms.SUPEROPT_WORDS)}/{len(roms.BASELINE_WORDS)} insns "
                f"\u00b7 Stage 1 {len(roms.ISOLATION_SUPEROPT_WORDS)}/{len(roms.ISOLATION_BASELINE_WORDS)} insns "
                f"\u00b7 Stage 2 {len(roms.MICROKERNEL_SUPEROPT_WORDS)}/{len(roms.MICROKERNEL_BASELINE_WORDS)} insns "
                f"\u00b7 Stage 3 Sv39+IPC {len(roms.STAGE3_SUPEROPT_WORDS)}/{len(roms.STAGE3_BASELINE_WORDS)} insns "
                f"({STAGE3_SUPEROPT_CYCLES}/{STAGE3_BASELINE_CYCLES} cyc) \u00b7 {summary}"
            )
        stream_event(
            args.endpoint,
            args.room,
            live_token,
            kind="status",
            text=text,
            module="PhysProofOS.Stage3Sv39Ipc",
            active=False,
        )
    for problem in problems:
        print(f"FAIL: {problem}", file=sys.stderr)
    print(f"{'FAILED' if problems else 'OK'}: {summary}{', published' if published else ''}", flush=True)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main())
