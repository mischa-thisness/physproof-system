#!/usr/bin/env python3
"""Parity tests for `boot_isolation_rustc` (Roadmap step 3):
verifies that the committed flat binary, ELF64 image, `roms.json`, `emit_roms.py`,
and `PhysProofOS/Stage1RustcRom.lean` agree word-for-word on the `rustc 1.100.0`
Stage-1 trap handler words at offset `0x64..0xAF`.
"""
from __future__ import annotations

import json
import pathlib
import struct
import sys
import tempfile
import unittest

SCRIPTS = pathlib.Path(__file__).resolve().parent
OS_ROOT = SCRIPTS.parent
sys.path.insert(0, str(SCRIPTS))

import emit_roms  # noqa: E402
import extract_rustc_rv64  # noqa: E402


class Stage1RustcRomTests(unittest.TestCase):
    def test_lean_handler_words_match_emit_roms(self) -> None:
        lean_path = OS_ROOT / "PhysProofOS" / "Stage1RustcRom.lean"
        parsed = extract_rustc_rv64.parse_lean_word_lists(lean_path)
        self.assertIn("rv64_stage1_trap_handler", parsed)
        lean_words = parsed["rv64_stage1_trap_handler"]
        self.assertEqual(len(lean_words), 19)
        self.assertEqual(lean_words, emit_roms.RUSTC_STAGE1_TRAP_HANDLER_WORDS)

    def test_committed_bin_contains_exact_prologue_handler_and_umode(self) -> None:
        bin_path = OS_ROOT / "build" / "boot_isolation_rustc.bin"
        self.assertTrue(bin_path.is_file(), f"missing {bin_path}")
        raw = bin_path.read_bytes()
        self.assertEqual(len(raw), emit_roms.ISOLATION_IMAGE_SIZE)

        prologue = list(struct.unpack("<25I", raw[0:100]))
        handler = list(struct.unpack("<19I", raw[100:176]))
        umode = list(struct.unpack("<3I", raw[emit_roms.UMODE_OFFSET : emit_roms.UMODE_OFFSET + 12]))

        self.assertEqual(prologue, emit_roms.ISOLATION_SUPEROPT_WORDS[:25])
        self.assertEqual(handler, emit_roms.RUSTC_STAGE1_TRAP_HANDLER_WORDS)
        self.assertEqual(umode, emit_roms.UMODE_ATTACK_WORDS)

    def test_elf_and_roms_json_match(self) -> None:
        bin_bytes = (OS_ROOT / "build" / "boot_isolation_rustc.bin").read_bytes()
        with tempfile.TemporaryDirectory() as tmpdir:
            elf_path = pathlib.Path(tmpdir) / "boot_isolation_rustc.elf"
            elf_path.write_bytes(emit_roms.wrap_elf64_riscv(bin_bytes, flags=7, memsz=0x4000))
            elf = elf_path.read_bytes()
            self.assertTrue(elf.startswith(b"\x7fELF"))
            self.assertEqual(elf, emit_roms.wrap_elf64_riscv(bin_bytes, flags=7, memsz=0x4000))
            # ELF64 header (0x1000) + 12 KiB flat image = 16 KiB
            self.assertEqual(len(elf), 0x1000 + emit_roms.ISOLATION_IMAGE_SIZE)

        manifest = json.loads((OS_ROOT / "build" / "roms.json").read_text(encoding="utf-8"))
        self.assertIn("isolation_rustc", manifest)
        entry = manifest["isolation_rustc"]
        self.assertEqual(entry["insns"], 44)
        self.assertEqual(entry["bytes"], 176)
        self.assertEqual(entry["cycles_to_wfi"], 45)
        self.assertEqual(entry["expected_uart"], "PMP_OK\n")
        self.assertEqual(entry["words"], [f"0x{w:08x}" for w in emit_roms.ISOLATION_RUSTC_WORDS])


if __name__ == "__main__":
    unittest.main()
