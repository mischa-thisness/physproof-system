#!/usr/bin/env python3
"""Boot the ROM images of `os/build` on `qemu-system-riscv64` and compare what they print.

Exits with 0 only if every ROM printed exactly its expected text; a missing emulator or image is an
error. Three images come from other scripts and must exist before:

    python3 scripts/emit_roms.py
    python3 scripts/rv64_superopt_search.py --check-lean PhysProofOS/SuperoptCerts.lean \\
        --emit-qemu-elf build/boot_superopt_certs.elf
    python3 scripts/rv64_cegis_superopt.py --check-lean PhysProofOS/SuperoptCryptoCerts.lean \\
        --emit-qemu-elf build/boot_superopt_crypto_certs.elf
    python3 scripts/boot_roms.py
"""
from __future__ import annotations

import pathlib
import shutil
import sys

import emit_roms
from lean_os_superopt import QEMU_BINARY, run_qemu_elf

BUILD = pathlib.Path(__file__).resolve().parent.parent / "build"
ROMS = {
    "boot_baseline": "OK",
    "boot_superopt": "OK",
    "boot_isolation": "PMP_OK",
    "boot_isolation_superopt": "PMP_OK",
    "boot_isolation_rustc": "PMP_OK",
    "boot_microkernel": "SYS_OK",
    "boot_microkernel_superopt": "SYS_OK",
    "boot_stage3": "IPC_MAC_REJ_MMU_OK",
    "boot_stage3_superopt": "IPC_MAC_REJ_MMU_OK",
    "boot_superopt_certs": "SOPT_OK",
    "boot_superopt_rom_splice": "SPLICE_OK",
    "boot_superopt_crypto_certs": "CEGIS_OK",
    "boot_pcc_wire_gate": "PCC_REJ_GATE_OK",
}


def main(build: pathlib.Path = BUILD) -> int:
    if not shutil.which(QEMU_BINARY):
        print(f"ERROR: {QEMU_BINARY} not found in PATH; no ROM was booted", file=sys.stderr)
        return 1
    # The spliced ROM is kept only as a flat image.
    splice = build / "boot_superopt_rom_splice"
    elf = emit_roms.wrap_elf64_riscv(splice.with_suffix(".bin").read_bytes(), flags=7, memsz=0x4000)
    splice.with_suffix(".elf").write_bytes(elf)

    failed = 0
    for name, expected in ROMS.items():
        boot = run_qemu_elf(build / f"{name}.elf", expected)
        ok = boot["uart"] is not None and str(boot["uart"]).strip() == expected
        failed += not ok
        shown = repr(boot["uart"]) if boot["uart"] is not None else boot["detail"]
        print(f"{'PASS' if ok else 'FAIL'}  {name}: {shown}" + ("" if ok else f", expected {expected!r}"), flush=True)
    print(f"{len(ROMS) - failed}/{len(ROMS)} ROMs printed the expected text")
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())
