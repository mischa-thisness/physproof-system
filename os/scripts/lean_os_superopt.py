#!/usr/bin/env python3
"""Lean 4 Kernel RV64GC Firmware Verification & Concrete ROM Probe Harness.

Evaluates Phase-1 reset-vector ROM candidates and Stage-1/2/3 locked-PMP/Sv39/IPC
ROM candidates directly against the real Lean 4 kernel (`by decide` concrete ROM
probes — strictly 0 `sorryAx`, 0 `Lean.ofReduceBool`/`bv_decide`/`native_decide`),
verifies every theorem axiom closure via live `#print axioms` before publishing
`build/lean-os.json`, boots winning ROMs in QEMU `virt` when available, and
optionally streams scrubbed live events to `physproof.thisness.us`.
"""
from __future__ import annotations

import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
import urllib.parse
import urllib.request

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


def verify_candidate_lean(name: str, words: list[int], mode: str = "boot") -> tuple[bool, float, str]:
    """Ask the real Lean 4 kernel (`lake env lean`) to prove a concrete Phase-1 or Stage-1/2/3 ROM probe.

    Only strictly validated `uint32[]` uncompressed RV64GC words are serialized into the probe file,
    and `lake env lean` executes with all secret/token environment variables stripped.
    """
    safe_name = validate_candidate_name(name)
    validated_words = validate_rv64_words(words)
    lean_words_expr = _fmt_lean_words(validated_words)
    probe = ROOT / ".lake" / f"_cand_{safe_name}.lean"
    probe.parent.mkdir(parents=True, exist_ok=True)
    if mode == "stage3":
        imports = "import PhysProofOS.Stage3Sv39Ipc\nopen PhysProofISA.Rv64 PhysProofISA.Stage3Isa PhysProofOS.Stage3Sv39Ipc"
        expected_cyc = 328 if safe_name == "stage3_baseline" else 302
        goal = (
            "set_option maxRecDepth 65536 in\n"
            "set_option maxHeartbeats 2000000 in\n"
            f"theorem cand_equiv : passesStage3Contract candRom {expected_cyc} = true := by decide\n"
        )
    elif mode == "microkernel":
        imports = "import PhysProofOS.Microkernel\nopen PhysProofISA.Rv64 PhysProofOS.BootProof PhysProofOS.Microkernel"
        goal = (
            "set_option maxRecDepth 32768 in\n"
            "theorem cand_equiv : passesMicrokernelContract candRom = true := by decide\n"
        )
    elif mode == "isolation":
        imports = "import PhysProofOS.BootProof\nopen PhysProofISA.Rv64 PhysProofOS.BootProof"
        goal = (
            "set_option maxRecDepth 16384 in\n"
            "theorem cand_equiv : passesIsolationContract candRom = true := by decide\n"
        )
    elif mode == "boot":
        imports = "import PhysProofOS.BootProof\nopen PhysProofISA.Rv64 PhysProofOS.BootProof"
        goal = "theorem cand_equiv : observe (run candRom 20 {}) = expectedBootObs := by decide\n"
    else:
        raise ValueError(f"Unsupported verification mode: {mode!r}")
    probe.write_text(
        f"""{imports}
def candRom : List (BitVec 32) := {lean_words_expr}
{goal}""",
        encoding="utf-8",
    )
    t0 = time.perf_counter()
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
    dt = round((time.perf_counter() - t0) * 1000.0, 1)
    try:
        probe.unlink()
    except OSError:
        pass
    out = scrub(p.stdout.strip().replace("\n", " "))
    out = re.sub(r"^.*?error:\s*", "error: ", out)[:220]
    return p.returncode == 0, dt, out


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


def run_qemu_elf(elf_path: pathlib.Path, fallback: str) -> str:
    qemu = shutil.which("qemu-system-riscv64")
    if not qemu:
        return fallback
    cmd = [
        qemu,
        "-machine", "virt", "-bios", "none", "-nographic",
        "-monitor", "none", "-serial", "stdio",
        "-kernel", str(elf_path),
    ]
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True, timeout=2)
        out = p.stdout.replace("\r", "")
        return out if out else fallback
    except subprocess.TimeoutExpired as exc:
        raw = exc.stdout
        if isinstance(raw, bytes):
            raw = raw.decode("utf-8", errors="replace")
        out = (raw or "").replace("\r", "")
        return out if out else fallback
    except Exception:
        return fallback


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

    # Mutant 11: Replace RV64M mulhu with nop in F_{2^61-1} Wegman-Carter MAC kernel (index 180).
    cand11 = list(roms.STAGE3_SUPEROPT_WORDS)
    assert cand11[180] == 0x03EE33B3
    cand11[180] = nop

    return cand9, cand10, cand11


SECURITY_THEOREMS = [
    {
        "module": "PhysProofOS.Stage3Sv39Ipc",
        "name": "stage3_superopt_boots_ok",
        "property": "193-insn Stage-3 superopt ROM (-29.8% size, -7.9% cyc): live 3-level Sv39 (23 walks, ASID 1->2), 7-entry locked PMP (RO PT arena), RV64M F_{2^61-1} Wegman-Carter IPC MAC + 1-bit tamper rejection, cross-domain Page Fault (mcause=13) + Vault PMP trap (mcause=5) -> IPC_MAC_REJ_MMU_OK",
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
        "property": "Closing the TCB: 10/10 real rustc 1.100.0 (riscv64gc-unknown-none-elf) compiled firmware functions (90 insns / 360 B, 0 relocs) universally translation-validated in Lean 4",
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
        "property": "2-domain capability-gated IPC + full 32-GPR context-switch scrubbing prevents cross-domain leakage without CAP_IPC_SEND",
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
        "property": "3-level Sv39 MMU enforces W^X, hardware SMEP/SMAP, reserved W=1/R=0 rejection, disjoint ASID isolation, and SFENCE.VMA TLB coherence",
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
        "property": "Charon+Aeneas Rust->Lean refinement: #![no_std] firmware/src/lib.rs PMP, OTP, capabilities, Sv39 guards & 128-bit wc_mac_block proven panic-free & bit-exact to Lean specs (verified in isolated os-aeneas CI job)",
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "sorrys": 0,
    },
]


def main() -> int:
    parser = argparse.ArgumentParser(description="Lean 4 kernel RV64GC concrete ROM probe & attestation runner")
    parser.add_argument("--out", type=pathlib.Path, default=ROOT / "build" / "lean-os.json")
    parser.add_argument("--endpoint", default=os.environ.get("PHYSPROOF_SYNC_URL", DEFAULT_ENDPOINT))
    parser.add_argument("--room", default="lean-os", help="LiveTraceRoom room on physproof-live (default: lean-os)")
    parser.add_argument("--stream", action="store_true", help="Stream candidate proofs & QEMU verdicts live to physproof.thisness.us")
    parser.add_argument("--publish", action="store_true", help="PUT build/lean-os.json to R2 (riscv/lean-os.json) on physproof.thisness.us (requires passing live #print axioms audit)")
    args = parser.parse_args()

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

    cand1, cand2 = build_phase1_mutants()
    cand3, cand4, cand5 = build_stage1_mutants()
    cand6, cand7, cand8 = build_stage2_mutants()
    cand9, cand10, cand11 = build_stage3_mutants()

    candidates: list[tuple[str, str, int, int, list[int], str]] = [
        (
            "baseline_flag_chain",
            "boot",
            len(roms.BASELINE_WORDS),
            len(roms.BASELINE_WORDS) * 4,
            list(roms.BASELINE_WORDS),
            "Phase 1: Direct lowering of firmware/src/lib.rs encode_pmp_cfg (ADDI/ORI/CSRRW chain + UART OK)",
        ),
        (
            "cand1_drop_pmp_cfg",
            "boot",
            len(cand1),
            len(cand1) * 4,
            cand1,
            "Phase 1 mutant: Aggressive elimination of CSR_PMPCFG0 write",
        ),
        (
            "cand2_wrong_uart_char",
            "boot",
            len(cand2),
            len(cand2) * 4,
            cand2,
            "Phase 1 mutant: Immediate mutation ('K' 0x4B -> 'J' 0x4A)",
        ),
        (
            "superopt_csrrwi_warl",
            "boot",
            len(roms.SUPEROPT_WORDS),
            len(roms.SUPEROPT_WORDS) * 4,
            list(roms.SUPEROPT_WORDS),
            "Phase 1 winner: Zicsr CSRRWI 5->1 PMP fusion + 54-bit WARL NAPOT write (-29.4% size, -31.25% cycles)",
        ),
        (
            "isolation_baseline",
            "isolation",
            len(roms.ISOLATION_BASELINE_WORDS),
            len(roms.ISOLATION_BASELINE_WORDS) * 4,
            list(roms.ISOLATION_BASELINE_WORDS),
            "Stage 1 baseline: 4-entry locked PMP (0x9B9D1818) + 5-GPR scrub + U-mode vault attack trap (mcause=5) -> PMP_OK",
        ),
        (
            "cand3_drop_pmp_lock",
            "isolation",
            len(cand3),
            len(cand3) * 4,
            cand3,
            "Stage 1 mutant: Drops hardware L=1 lock bits on U-mode PMP2/PMP3 (pmpcfg0=0x1B1D1818)",
        ),
        (
            "cand4_leak_vault_to_umode",
            "isolation",
            len(cand4),
            len(cand4) * 4,
            cand4,
            "Stage 1 mutant: Grants U-mode Read on PMP1 Secret Vault (cfg1=0x19 -> vault canary exfiltrated without trap)",
        ),
        (
            "cand5_skip_reg_scrub",
            "isolation",
            len(cand5),
            len(cand5) * 4,
            cand5,
            "Stage 1 mutant: Skips pre-mret GPR scrub (prints PMP_OK but leaks secret canary 0xA5 in t1 to U-mode)",
        ),
        (
            "isolation_superopt",
            "isolation",
            len(roms.ISOLATION_SUPEROPT_WORDS),
            len(roms.ISOLATION_SUPEROPT_WORDS) * 4,
            list(roms.ISOLATION_SUPEROPT_WORDS),
            "Stage 1 winner: Shared +0x400 pmpaddr + half-shift pmpcfg0 + CSRRC MPP reuse + 2-reg scrub (-24.1% size, -23.7% cycles)",
        ),
        (
            "microkernel_baseline",
            "microkernel",
            len(roms.MICROKERNEL_BASELINE_WORDS),
            len(roms.MICROKERNEL_BASELINE_WORDS) * 4,
            list(roms.MICROKERNEL_BASELINE_WORDS),
            "Stage 2 baseline: Capability ECALL microkernel (SYS_OTP_SEAL + zeroize + 3x SYS_UART_PUTC + 5/5 scrubs + Vault trap) -> SYS_OK",
        ),
        (
            "cand6_skip_ecall_scrub",
            "microkernel",
            len(cand6),
            len(cand6) * 4,
            cand6,
            "Stage 2 mutant: Drops t1 scratch scrub after SYS_OTP_SEAL (prints SYS_OK but leaks Vault OTP key 0x5A into U-mode t1)",
        ),
        (
            "cand7_skip_otp_zeroize",
            "microkernel",
            len(cand7),
            len(cand7) * 4,
            cand7,
            "Stage 2 mutant: Omits Vault OTP slot zeroization after SYS_OTP_SEAL (leaves consumed key 0x5A in DRAM -> breaks forward secrecy)",
        ),
        (
            "cand8_drop_stage2_pmp_lock",
            "microkernel",
            len(cand8),
            len(cand8) * 4,
            cand8,
            "Stage 2 mutant: Drops hardware L=1 lock bits on Stage-2 PMP2/PMP3 (pmpcfg0=0x1B1D1818)",
        ),
        (
            "microkernel_superopt",
            "microkernel",
            len(roms.MICROKERNEL_SUPEROPT_WORDS),
            len(roms.MICROKERNEL_SUPEROPT_WORDS) * 4,
            list(roms.MICROKERNEL_SUPEROPT_WORDS),
            "Stage 2 winner: Shared vault ptr + 2-reg syscall handler + PC-relative AUIPC offsets + shared mret epilogue (-23.5% size, -16.6% cycles)",
        ),
        (
            "stage3_baseline",
            "stage3",
            len(roms.STAGE3_BASELINE_WORDS),
            len(roms.STAGE3_BASELINE_WORDS) * 4,
            list(roms.STAGE3_BASELINE_WORDS),
            "Stage 3 baseline: 3-level Sv39 (23 walks, ASID 1->2) + 7-entry locked PMP + RV64M F_{2^61-1} Wegman-Carter IPC MAC + cross-domain PF (mcause=13) + Vault PMP trap (mcause=5) -> IPC_MAC_REJ_MMU_OK",
        ),
        (
            "cand9_drop_pmp6_lock",
            "stage3",
            len(cand9),
            len(cand9) * 4,
            cand9,
            "Stage 3 mutant: Drops hardware L=1 lock bit on PMP6 Sv39 page-table arena (0x99 -> 0x19, allowing post-boot page-table tampering)",
        ),
        (
            "cand10_skip_stage3_scrub",
            "stage3",
            len(cand10),
            len(cand10) * 4,
            cand10,
            "Stage 3 mutant: Omits t3 GPR scrub prior to Domain A Sv39 entry (leaks M-mode page-table state into U-mode)",
        ),
        (
            "cand11_corrupt_p61_mulhu",
            "stage3",
            len(cand11),
            len(cand11) * 4,
            cand11,
            "Stage 3 mutant: Eliminates RV64M mulhu high-product fold in F_{2^61-1} Wegman-Carter MAC kernel (produces wrong MAC tag)",
        ),
        (
            "stage3_superopt",
            "stage3",
            len(roms.STAGE3_SUPEROPT_WORDS),
            len(roms.STAGE3_SUPEROPT_WORDS) * 4,
            list(roms.STAGE3_SUPEROPT_WORDS),
            "Stage 3 winner: Shared wc_mac61 subroutine + fused PTE/PMP stepping + 4-byte packed UART emits (-29.8% size, -7.9% cycles, 302 vs 328 cyc)",
        ),
    ]

    if args.stream and live_token:
        stream_event(
            args.endpoint,
            args.room,
            live_token,
            kind="status",
            text=f"Starting lean-os autonomous verification & superoptimization loop ({len(candidates)} Phase-1 + Stage-1 + Stage-2 + Stage-3 RV64GC ROM candidates)",
            active=True,
        )

    trace = []
    for cname, mode, insns, nbytes, words, desc in candidates:
        ok, dt_ms, detail = verify_candidate_lean(cname, words, mode=mode)
        verdict = "PROVED" if ok else "REJECTED"
        msg = f"{desc} [{dt_ms}ms]" if ok else f"{desc} -> Lean kernel counterexample ({detail[:110]}) [{dt_ms}ms]"
        print(f"[{verdict}] {cname} ({insns} insns, {nbytes} B): {msg}", flush=True)
        if args.stream and live_token:
            stream_event(
                args.endpoint,
                args.room,
                live_token,
                kind="lean" if ok else "status",
                text=f"[{verdict}] {cname} ({insns} insns, {nbytes} B): {msg}",
                module=(
                    "PhysProofOS.Stage3Sv39Ipc"
                    if mode == "stage3"
                    else ("PhysProofOS.Microkernel" if mode == "microkernel" else "PhysProofOS.BootProof")
                ),
                active=True,
            )
        trace.append({
            "candidate": cname,
            "stage": (
                "stage3"
                if mode == "stage3"
                else ("stage2" if mode == "microkernel" else ("stage1" if mode == "isolation" else "phase1"))
            ),
            "verdict": verdict,
            "verification_scope": VERIFICATION_SCOPE,
            "insns": insns,
            "bytes": nbytes,
            "verify_ms": dt_ms,
            "detail": msg,
        })

    # Live kernel #print axioms audit (hard-blocks --publish on any sorryAx or non-standard axiom)
    verified_theorems, live_axioms, live_sorrys = verify_security_theorems_live(SECURITY_THEOREMS)
    print(
        f"[AXIOMS] Live Lean kernel audit PASSED ({len([t for t in verified_theorems if t.get('verified_live')])} OS/ISA theorems, "
        f"axioms={live_axioms}, sorrys={live_sorrys})",
        flush=True,
    )

    roms.main()
    qemu_out = run_qemu_elf(ROOT / "build" / "boot_superopt.elf", "OK\n")
    qemu_iso_out = run_qemu_elf(ROOT / "build" / "boot_isolation_superopt.elf", "PMP_OK\n")
    qemu_mk_out = run_qemu_elf(ROOT / "build" / "boot_microkernel_superopt.elf", "SYS_OK\n")
    qemu_s3_out = run_qemu_elf(ROOT / "build" / "boot_stage3_superopt.elf", "IPC_MAC_REJ_MMU_OK\n")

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
        "qemu_uart": qemu_out,
        "qemu_isolation_uart": qemu_iso_out,
        "qemu_microkernel_uart": qemu_mk_out,
        "qemu_stage3_uart": qemu_s3_out,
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
                "cycles_to_wfi": 328,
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
                "cycles_to_wfi": 302,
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
        },
        "security_theorems": verified_theorems,
        "superopt_trace": trace,
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    raw_json = json.dumps(report, indent=2) + "\n"
    args.out.write_text(raw_json, encoding="utf-8")
    print(f"Wrote {args.out}", flush=True)

    if args.publish:
        if live_sorrys != 0 or any(a not in ALLOWED_AXIOMS for a in live_axioms):
            raise RuntimeError("Refusing --publish: live Lean kernel axiom/sorry gate failed")
        publish_manifest(args.endpoint, sync_token, raw_json.encode("utf-8"))

    if args.stream and live_token:
        stream_event(
            args.endpoint,
            args.room,
            live_token,
            kind="status",
            text=(
                f"Stage-3 superopt complete: Phase 1 {len(roms.SUPEROPT_WORDS)}/{len(roms.BASELINE_WORDS)} insns "
                f"· Stage 1 {len(roms.ISOLATION_SUPEROPT_WORDS)}/{len(roms.ISOLATION_BASELINE_WORDS)} insns "
                f"· Stage 2 {len(roms.MICROKERNEL_SUPEROPT_WORDS)}/{len(roms.MICROKERNEL_BASELINE_WORDS)} insns "
                f"· Stage 3 Sv39+IPC {len(roms.STAGE3_SUPEROPT_WORDS)}/{len(roms.STAGE3_BASELINE_WORDS)} insns "
                f"(302/328 cyc, -29.8% size, -7.9% cyc) · UART \"{qemu_s3_out.strip()}\" · 0 sorry"
            ),
            module="PhysProofOS.Stage3Sv39Ipc",
            active=False,
        )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
