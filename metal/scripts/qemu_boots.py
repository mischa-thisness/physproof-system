#!/usr/bin/env python3
"""Boots the RV64GC bare-metal images on `qemu-system-riscv64` and checks the text they print.

Writes `build/evidence/qemu-boots.json` for `build_metal_status.py`. Exits with 0 only if every image
printed all its tokens and no failure message; a missing emulator or image is an error, not a pass.
So is an image older than one of the source files that Cargo names in the `.d` file beside it.

    node scripts/build_stage0.mjs --rv64
    cargo build --manifest-path integration/vm-stage0-bins/Cargo.toml --target riscv64gc-unknown-none-elf --release \\
        --bin vm-stage0-flight --bin noetheron-rv64-self-verify
    python3 scripts/qemu_boots.py

Pure Python standard library.
"""
from __future__ import annotations

import pathlib
import re
import shutil
import subprocess
import sys
from typing import Any

import record_evidence
from record_evidence import EVIDENCE_DIR, METAL_ROOT, discard_evidence, write_evidence

EVIDENCE_NAME = "qemu-boots"
QEMU = "qemu-system-riscv64"
TARGET_DIR = "target/riscv64gc-unknown-none-elf/release"
TIMEOUT_S = 10.0

# Image name -> text it must print on the UART. Not every image stops QEMU, so a boot may run until the
# time limit; what was printed by then decides.
RV64_BOOTS: dict[str, tuple[str, ...]] = {
    "vm-stage0": (
        "STAGE0_AUTH_OK",
        "STAGE0_VCG_OK",
        "STAGE0_LRAT_OK",
        "STAGE0_VERIFIED_BOOT",
        "VM_PCBM_OK",
        "PCBM_HALT_OK",
    ),
    "vm-stage0-flight": (
        "STAGE0_TAMPER_REJECT_OK",
        "STAGE0_VCG_OK",
        "STAGE0_LRAT_OK",
        "STAGE0_VERIFIED_BOOT",
        "FLIGHT_CONVERGED_OK",
        "PCBM_HALT_OK",
    ),
    "noetheron-rv64-self-verify": (
        "NOETHERON_RV64GC_BOOT",
        "NOETHERON_BDAG_OK",
        "NOETHERON_SPOOF94_REJECTED",
        "NOETHERON_EDAG_CLASS_A_OK",
        "NOETHERON_EDAG_MUTANT_REJECTED",
        "NOETHERON_RV64GC_SELF_VERIFY_PASS",
    ),
}

CRATES = {
    "vm-stage0": "tcb/vm-stage0",
    "vm-stage0-flight": "integration/vm-stage0-bins",
    "noetheron-rv64-self-verify": "integration/vm-stage0-bins",
}
IMAGES = {name: METAL_ROOT / crate / TARGET_DIR / name for name, crate in CRATES.items()}


def boot(qemu: str, image: pathlib.Path, timeout_s: float = TIMEOUT_S) -> str:
    """UART output of `image` until QEMU exits or the time limit."""
    cmd = [qemu, "-machine", "virt", "-bios", "none", "-nographic", "-serial", "mon:stdio", "-kernel", str(image)]
    try:
        out = subprocess.run(
            cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=timeout_s
        ).stdout
    except subprocess.TimeoutExpired as exc:
        out = exc.stdout or b""
    return out.decode("utf-8", errors="replace")


def check_boot(name: str, uart: str) -> dict[str, Any]:
    printed = re.findall(r"\w+", uart)
    missing = [tok for tok in RV64_BOOTS[name] if tok not in printed]
    errors = [word for word in printed if word.endswith(("_FAIL", "_FAULT", "_PANIC", "_DENY"))]
    return {"status": "fail" if missing or errors else "pass", "missing": missing, "errors": errors}


def newer_sources(image: pathlib.Path) -> list[str]:
    """The source files of `image`, as listed by Cargo in `<image>.d`, that are gone or newer than it."""
    dep_info = image.with_name(image.name + ".d")
    if not dep_info.is_file():
        return [f"{dep_info.name} (missing)"]
    built = image.stat().st_mtime_ns
    # "target: source source ...", with spaces inside a path written as "\ ".
    sources = re.split(r"(?<!\\)\s+", dep_info.read_text(encoding="utf-8").partition(": ")[2].strip())
    paths = [METAL_ROOT / src.replace("\\ ", " ") for src in sources if src]
    return [str(path) for path in paths if not path.exists() or path.stat().st_mtime_ns > built]


def main(
    images: dict[str, pathlib.Path] = IMAGES, evidence_dir: pathlib.Path = EVIDENCE_DIR, timeout_s: float = TIMEOUT_S
) -> int:
    discard_evidence(EVIDENCE_NAME, evidence_dir)
    source = record_evidence.source_state()
    qemu = shutil.which(QEMU)
    if not qemu:
        print(f"ERROR: {QEMU} not found in PATH; no image was booted", file=sys.stderr)
        return 1
    absent = [name for name in RV64_BOOTS if not images[name].is_file()]
    if absent:
        print(f"ERROR: image not built: {', '.join(absent)}; no image was booted", file=sys.stderr)
        return 1
    stale = {name: newer for name in RV64_BOOTS if (newer := newer_sources(images[name]))}
    if stale:
        for name, newer in stale.items():
            print(f"ERROR: {name} was not built from the present source: {', '.join(newer)}", file=sys.stderr)
        print("ERROR: build the images again; no image was booted", file=sys.stderr)
        return 1
    boots = {}
    for name in RV64_BOOTS:
        uart = boot(qemu, images[name], timeout_s)
        print(uart)
        boots[name] = check_boot(name, uart)
        print(f"[{name}] {boots[name]}")
    rc = 0 if all(b["status"] == "pass" for b in boots.values()) else 1
    record = {"command": "scripts/qemu_boots.py", "exit_code": rc, "boots": boots}
    return rc if write_evidence(EVIDENCE_NAME, record, evidence_dir, source) else 1


if __name__ == "__main__":
    raise SystemExit(main())
