#!/usr/bin/env python3
"""One entry point for the checks of this repository.

    python3 scripts/check.py            run every check that the installed tools allow
    python3 scripts/check.py --quick    only the checks that need no Lean build, in under a minute
    python3 scripts/check.py NAME ...   run these checks, after the checks they depend on
    python3 scripts/check.py --list     show the checks, and which tools are missing

Each check prints one line with its result and time; its output is in build/check/NAME.log. A check
whose tool is missing is SKIPPED and listed again at the end with a hint how to install the tool.
The exit code is 0 only if nothing failed; with --require-all a skipped check also counts as failed.

To add a check, add an entry to CHECKS below the checks it depends on. A `test_*.py` file next to the
scripts needs no entry: `unit-tests` runs all that no other check names.

Not covered, only in ci-silicon.yml: the SKY130 layout run (LibreLane).
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import time
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
LOG_DIR = REPO / "build" / "check"
TEST_GLOBS = ("scripts/test_*.py", "*/scripts/test_*.py")
RV64 = "riscv64gc-unknown-none-elf"
WASM = "wasm32-unknown-unknown"
# `rustc_*` proofs are about the machine code of exactly this compiler.
RUSTC_PINNED = "1.100.0"


# ---------------------------------------------------------------- tools


def has_rust_target(target: str, toolchain: str | None = None) -> bool:
    # Without RUSTUP_AUTO_INSTALL=0, rustup would download a toolchain that is only looked for here.
    env = {**os.environ, "RUSTUP_AUTO_INSTALL": "0", **({"RUSTUP_TOOLCHAIN": toolchain} if toolchain else {})}
    try:
        res = subprocess.run(["rustc", "--print", "target-libdir", "--target", target], env=env, capture_output=True, text=True)
    except OSError:
        return False
    return res.returncode == 0 and Path(res.stdout.strip()).is_dir()


@dataclass(frozen=True)
class Tool:
    hint: str
    found: Callable[[], bool]


def program(name: str, hint: str) -> Tool:
    return Tool(hint, lambda: shutil.which(name) is not None)


TOOLS: dict[str, Tool] = {
    "lake": program("lake", "install elan: https://github.com/leanprover/elan"),
    "cargo": program("cargo", "install rustup: https://rustup.rs"),
    "node": program("node", "install Node.js: https://nodejs.org"),
    "llvm-objcopy": Tool(
        "install LLVM (package `llvm`), or set LLVM_OBJCOPY",
        lambda: any(shutil.which(p) for p in (os.environ.get("LLVM_OBJCOPY"), "llvm-objcopy", "rust-objcopy") if p),
    ),
    "qemu-system-riscv64": program("qemu-system-riscv64", "install QEMU for RISC-V (Debian, Ubuntu: qemu-system-riscv; Arch: qemu-system-riscv; macOS: brew install qemu)"),
    "verilator": program("verilator", "install the package `verilator`"),
    "iverilog": program("iverilog", "install the package `iverilog`"),
    "yosys": program("yosys", "install the package `yosys`"),
    "sail_riscv_sim": program("sail_riscv_sim", "unpack a release of https://github.com/riscv/sail-riscv and add its bin/ to PATH (scripts/lockstep/README.md)"),
    f"Rust target {WASM}": Tool(f"rustup target add {WASM}", lambda: has_rust_target(WASM)),
    f"Rust target {RV64}": Tool(f"rustup target add {RV64}", lambda: has_rust_target(RV64)),
    f"rustc {RUSTC_PINNED} for {RV64}": Tool(
        f"rustup toolchain install {RUSTC_PINNED} --profile minimal --target {RV64}", lambda: has_rust_target(RV64, RUSTC_PINNED)
    ),
    "Mathlib for os-aeneas": Tool(
        "cd os-aeneas && lake exe cache get (downloads several GB)", lambda: (REPO / "os-aeneas/.lake/packages/mathlib").is_dir()
    ),
}


# ---------------------------------------------------------------- checks


@dataclass(frozen=True)
class Step:
    argv: tuple[str, ...]
    cwd: str = "."
    env: Mapping[str, str] = field(default_factory=dict)


def run(*argv: str, cwd: str = ".", **env: str) -> Step:
    return Step(argv, cwd, env)


def py(script: str, *args: str, cwd: str = ".", **env: str) -> Step:
    """A Python script of the repository; `script` is relative to `cwd`."""
    return Step((sys.executable, script, *args), cwd, env)


@dataclass(frozen=True)
class Check:
    name: str
    about: str
    steps: tuple[Step, ...]
    needs: tuple[str, ...] = ()
    after: tuple[str, ...] = ()
    quick: bool = False


CHECKS: list[Check] = [
    Check("layout", "toolchain parity and package boundaries", (py("scripts/check_layout.py"),), quick=True),
    Check("trust-surface", "text scan for forbidden Lean and Rust constructs", (py("scripts/check_trust_surface.py", "--self-test"),), quick=True),
    Check("unit-tests", "tests of the scripts", (), quick=True),  # the steps are added below
    Check(
        "superopt-certs",
        "the optimizers still produce the committed Lean certificates",
        (
            py("scripts/rv64_superopt_search.py", "--check-lean", "PhysProofOS/SuperoptCerts.lean", cwd="os"),
            py("scripts/rv64_cegis_superopt.py", "--check-lean", "PhysProofOS/SuperoptCryptoCerts.lean", cwd="os"),
        ),
        quick=True,
    ),
    Check(
        "cartpole-bytes",
        "the byte lists of os/PhysProofOS/CartPoleBytecode.lean equal the committed CartPole payload",
        (py("scripts/extract_cartpole_words.py", "--check"), py("scripts/extract_cartpole_words.py", "--self-test")),
        quick=True,
    ),
    Check("metal-crates", "metal/: no external crates, tcb/ closed and without unsafe code", (py("scripts/check_metal_crates.py"),), needs=("cargo",), quick=True),
    # Rust
    Check("metal-tests", "cargo tests of metal/", (run("cargo", "test", "--workspace", "--release", cwd="metal"),), needs=("cargo",)),
    Check(
        "firmware-tests",
        "cargo tests of os/firmware",
        (run("cargo", "test", cwd="os/firmware"), run("cargo", "test", "--features", "aeneas", cwd="os/firmware")),
        needs=("cargo",),
    ),
    Check(
        "rustc-parity",
        "the firmware still compiles to the machine code in the proofs",
        (
            py(
                "scripts/extract_rustc_rv64.py",
                "--verify-against", "PhysProofOS/RustcValidation.lean",
                "--verify-against", "PhysProofOS/RustcCryptoValidation.lean",
                "--verify-against", "PhysProofOS/Stage1RustcRom.lean",
                cwd="os", RUSTUP_TOOLCHAIN=RUSTC_PINNED,
            ),
        ),
        needs=("cargo", f"rustc {RUSTC_PINNED} for {RV64}"),
    ),
    # Lean
    Check("lean-isa", "build isa/", (run("lake", "build", cwd="isa"),), needs=("lake",)),
    Check("lean-os", "build os/", (run("lake", "build", cwd="os"),), needs=("lake",), after=("lean-isa",)),
    Check("lean-silicon", "build silicon/", (run("lake", "build", cwd="silicon"),), needs=("lake",), after=("lean-isa",)),
    Check("lean-integration", "build integration/", (run("lake", "build", cwd="integration"),), needs=("lake",), after=("lean-os", "lean-silicon")),
    Check(
        "lean-aeneas",
        "build the Rust to Lean refinement in os-aeneas/",
        (run("lake", "build", cwd="os-aeneas"),),
        needs=("lake", "Mathlib for os-aeneas"),
        after=("lean-isa",),
    ),
    Check("proof-gate-tests", "forged, unsound and unfinished proofs are rejected", (py("scripts/test_proof_gate.py"),), needs=("lake",)),
    Check(
        "proof-gate",
        "axioms of every constant, kernel replay of every module",
        (py("scripts/proof_gate.py"),),
        needs=("lake",),
        after=("lean-integration",),
    ),
    Check("epistemic", "headline theorems: no `sorry`, vacuity, statement shape", (py("scripts/run_epistemic_sweep.py", "--self-test"),), needs=("lake",), after=("lean-integration",)),
    Check(
        "superopt",
        "the kernel accepts the optimized ROMs and rejects the wrong ones",
        (py("scripts/lean_os_superopt.py", "--out", str(LOG_DIR / "lean-os.json"), cwd="os"),),
        needs=("lake",),
        after=("lean-os",),
    ),
    Check(
        "soc",
        "SoC axioms, RTL mutants, emitted Verilog, soc.wasm",
        (py("scripts/soc_loop.py", "--no-eda", "--out", str(LOG_DIR / "soc.json"), cwd="silicon"),),
        needs=("lake", "cargo", f"Rust target {WASM}"),
        after=("lean-integration",),
    ),
    # The machine models against each other
    Check(
        "lockstep",
        "the Lean, Rust and emulator models of the machine agree step by step",
        (py("scripts/lockstep/lockstep.py", "run"),),
        needs=("lake", "cargo"),
        after=("lean-silicon",),
    ),
    Check(
        "lockstep-faults",
        "the lockstep test finds every known fault in a copy of a model",
        (py("scripts/lockstep/lockstep.py", "faults"),),
        needs=("lake", "cargo"),
        after=("lockstep",),
    ),
    Check(
        "lockstep-sail",
        "the Lean models and the simulator of the official Sail model agree, also on the kernel images",
        (
            py("scripts/lockstep/lockstep.py", "roms", "--sail", "sail_riscv_sim"),
            py("scripts/lockstep/lockstep.py", "run", "--sail", "sail_riscv_sim"),
        ),
        needs=("lake", "cargo", "sail_riscv_sim"),
        after=("lockstep",),
    ),
    Check(
        "core64",
        "the printed Verilog of the RV64IM core and the instruction model agree step by step",
        (py("silicon/scripts/core_lockstep.py"), py("silicon/scripts/core_lockstep.py", "--faults")),
        needs=("lake", "verilator"),
        after=("lean-silicon",),
    ),
    Check(
        "core64-irq",
        "the printed Verilog of the core with interrupts and its model agree step by step",
        (py("silicon/scripts/core_irq_lockstep.py"),),
        needs=("lake", "verilator"),
        after=("lean-silicon",),
    ),
    Check(
        "core64-clint",
        "the printed Verilog of the core with CLINT timer and its model agree step by step",
        (py("silicon/scripts/core_clint_lockstep.py"), py("silicon/scripts/core_clint_lockstep.py", "--faults")),
        needs=("lake", "verilator"),
        after=("lean-silicon",),
    ),
    # Simulators and netlists
    Check(
        "eda",
        "lint, simulate and synthesize the Verilog, compare the netlist",
        (py("scripts/soc_loop.py", "--only", "eda", "--require-eda", cwd="silicon"),),
        needs=("verilator", "iverilog", "yosys"),
    ),
    Check(
        "os-boots",
        "boot the ROM images of os/ in QEMU",
        (
            py("scripts/emit_roms.py", cwd="os"),
            py("scripts/rv64_superopt_search.py", "--emit-qemu-elf", "build/boot_superopt_certs.elf", cwd="os"),
            py("scripts/rv64_cegis_superopt.py", "--emit-qemu-elf", "build/boot_superopt_crypto_certs.elf", cwd="os"),
            py("scripts/boot_roms.py", cwd="os"),
        ),
        needs=("qemu-system-riscv64",),
    ),
    Check(
        "metal-boots",
        "boot the RV64GC images of metal/ in QEMU",
        (
            run("node", "scripts/build_stage0.mjs", "--rv64", cwd="metal"),
            run(
                "cargo", "build", "--manifest-path", "integration/vm-stage0-bins/Cargo.toml", "--target", RV64, "--release",
                "--bin", "vm-stage0-flight", "--bin", "noetheron-rv64-self-verify",
                cwd="metal",
            ),
            py("scripts/qemu_boots.py", cwd="metal"),
        ),
        needs=("cargo", "node", "llvm-objcopy", f"Rust target {RV64}", "qemu-system-riscv64"),
    ),
    # Independent kernels
    Check(
        "proof-export",
        "export the headline proofs and check them with nanoda, native and in Wasm",
        (py("scripts/export_proofs.py", "--skip-build", "--out-dir", str(LOG_DIR / "proofs")),),
        needs=("lake", "cargo", "node", f"Rust target {WASM}"),
        after=("lean-integration",),
    ),
]


def unit_test_steps(repo: Path, checks: list[Check]) -> tuple[Step, ...]:
    """The self-tests of scripts, and every test file that is not a step of another check."""
    named = {(repo / step.cwd / arg).resolve() for check in checks for step in check.steps for arg in step.argv if arg.endswith(".py")}
    files = sorted(path for pattern in TEST_GLOBS for path in repo.glob(pattern) if path.resolve() not in named)
    return (
        *(py(path.relative_to(repo).as_posix()) for path in files),
        py("scripts/ndjson_signature_gate.py", "--self-test"),
        py("metal/scripts/verify_pcbm_demo.py", "--self-test"),
        py("metal/scripts/build_metal_status.py", "--self-test"),
        py("metal/tools/vmt-qemu-capture/capture_qemu_trace.py", "--self-test"),
    )


# ---------------------------------------------------------------- running

PASSED, FAILED, SKIPPED = "PASSED", "FAILED", "SKIPPED"
# What the test runners and scripts print when they leave a part out although they succeed.
_PART_NOT_RUN = re.compile(r"\bskipped=[1-9]|\b[1-9]\d* ignored\b|\bNOT RUN\b|\bSKIPPED\b")


@dataclass
class Result:
    status: str
    seconds: float = 0.0
    reason: str = ""
    parts_not_run: list[str] = field(default_factory=list)


def select(checks: list[Check], names: list[str]) -> list[Check]:
    """The named checks and everything they depend on, in the order of the table."""
    by_name = {check.name: check for check in checks}
    wanted: set[str] = set()

    def add(name: str) -> None:
        if name not in wanted:
            wanted.add(name)
            for dependency in by_name[name].after:
                add(dependency)

    for name in names:
        add(name)
    return [check for check in checks if check.name in wanted]


def run_steps(check: Check, steps: tuple[Step, ...], repo: Path, log: Path) -> Result:
    start = time.monotonic()
    log.parent.mkdir(parents=True, exist_ok=True)
    reason = ""
    with log.open("w", encoding="utf-8") as out:
        for step in steps:
            shown = " ".join(step.argv)
            print(f"$ cd {step.cwd} && {shown}", file=out, flush=True)
            try:
                code = subprocess.run(
                    step.argv, cwd=repo / step.cwd, env={**os.environ, **step.env}, stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT
                ).returncode
            except OSError as exc:
                print(exc, file=out)
                code = 127
            if code != 0:
                reason = f"exit code {code}: {shown}"
                break
    text = log.read_text(encoding="utf-8", errors="replace")
    parts = [line.strip() for line in text.splitlines() if not line.startswith("$ ") and _PART_NOT_RUN.search(line)]
    status = PASSED if steps and not reason else FAILED
    return Result(status, time.monotonic() - start, reason or ("" if steps else "the check has no steps"), parts)


def run_checks(selected: list[Check], tools: Mapping[str, Tool], repo: Path, log_dir: Path, all_checks: list[Check]) -> dict[str, Result]:
    results: dict[str, Result] = {}
    width = max(len(check.name) for check in selected)
    for check in selected:
        blocked = [f"{name} {results[name].status.lower()}" for name in check.after if results[name].status != PASSED]
        missing = [tool for tool in check.needs if not tools[tool].found()]
        if blocked:
            result = Result(SKIPPED, reason=", ".join(blocked))
        elif missing:
            result = Result(SKIPPED, reason="missing " + ", ".join(missing))
        else:
            if sys.stdout.isatty():
                print(f"running  {check.name}", end="\r", flush=True)
            steps = check.steps or unit_test_steps(repo, all_checks)
            result = run_steps(check, steps, repo, log_dir / f"{check.name}.log")
        results[check.name] = result
        note = f"  ({result.reason})" if result.reason else "  (not everything ran, see below)" if result.parts_not_run else ""
        print(f"{result.status:<8} {check.name:<{width}} {result.seconds:>7.1f} s{note}", flush=True)
    return results


def print_summary(results: dict[str, Result], tools: Mapping[str, Tool], checks: list[Check], log_dir: Path) -> None:
    for name, result in results.items():
        if result.status == FAILED:
            log = log_dir / f"{name}.log"
            tail = log.read_text(encoding="utf-8", errors="replace").splitlines()[-30:] if log.is_file() else []
            print(f"\n--- {name} failed, end of {log}:")
            print("\n".join(tail))

    count = {status: sum(1 for r in results.values() if r.status == status) for status in (PASSED, FAILED, SKIPPED)}
    print(f"\n{count[PASSED]} passed, {count[FAILED]} failed")
    skipped = {name: r for name, r in results.items() if r.status == SKIPPED}
    if skipped:
        print(f"{len(skipped)} SKIPPED, so not checked:")
        for name, result in skipped.items():
            print(f"  {name}: {result.reason}")
        needed = [tool for check in checks if check.name in skipped for tool in check.needs]
        for tool in dict.fromkeys(tool for tool in needed if not tools[tool].found()):
            print(f"  to get {tool}: {tools[tool].hint}")
    partial = {name: r.parts_not_run for name, r in results.items() if r.status == PASSED and r.parts_not_run}
    if partial:
        print("Passed, but left something out:")
        for name, lines in partial.items():
            for line in dict.fromkeys(lines):
                print(f"  {name}: {line}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("names", nargs="*", metavar="NAME", help="checks to run (see --list)")
    ap.add_argument("--list", action="store_true", help="list the checks and exit")
    ap.add_argument("--quick", action="store_true", help="only the checks marked `quick`")
    ap.add_argument("--all", action="store_true", help="all checks (the default)")
    ap.add_argument("--require-all", action="store_true", help="fail if anything was skipped")
    args = ap.parse_args(argv)
    known = [check.name for check in CHECKS]
    if unknown := [name for name in args.names if name not in known]:
        ap.error(f"unknown check {', '.join(unknown)}; choose from {', '.join(known)}")
    if bool(args.names) + args.quick + args.all > 1:
        ap.error("use only one of NAME, --quick and --all")

    # The installers of elan and rustup put their programs here, but a new shell may not know it yet.
    os.environ["PATH"] = os.pathsep.join([os.environ.get("PATH", ""), str(Path.home() / ".elan/bin"), str(Path.home() / ".cargo/bin")])

    if args.list:
        width = max(map(len, known))
        for check in CHECKS:
            missing = [tool for tool in check.needs if not TOOLS[tool].found()]
            print(f"{check.name:<{width}}  {'quick' if check.quick else '     '}  {check.about}" + (f"  [missing: {', '.join(missing)}]" if missing else ""))
        return 0

    names = args.names or [check.name for check in CHECKS if check.quick or not args.quick]
    results = run_checks(select(CHECKS, names), TOOLS, REPO, LOG_DIR, CHECKS)
    print_summary(results, TOOLS, CHECKS, LOG_DIR)
    incomplete = any(r.status == SKIPPED or r.parts_not_run for r in results.values())
    return 1 if any(r.status == FAILED for r in results.values()) or (args.require_all and incomplete) else 0


if __name__ == "__main__":
    raise SystemExit(main())
