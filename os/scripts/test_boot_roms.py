#!/usr/bin/env python3
"""Unit tests for boot_roms.py with a stand-in for QEMU that prints the text stored in the image."""
from __future__ import annotations

import contextlib
import io
import os
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import boot_roms  # noqa: E402
import lean_os_superopt  # noqa: E402

FAKE_QEMU = '#!/bin/sh\nfor image; do :; done\nif grep -q SPLICE_OK "$image"; then printf "SPLICE_OK\\r\\n"; else cat "$image"; fi\n'


@unittest.skipIf(os.name == "nt", "the fake emulator is a shell script")
class BootRomsTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = pathlib.Path(tmp.name)
        for name, text in boot_roms.ROMS.items():
            (self.dir / f"{name}.elf").write_text(f"{text}\r\n", encoding="utf-8")
        (self.dir / "boot_superopt_rom_splice.bin").write_bytes(b"SPLICE_OK")
        self.qemu = self.dir / boot_roms.QEMU_BINARY
        self.qemu.write_text(FAKE_QEMU, encoding="utf-8")
        self.qemu.chmod(0o755)

    def boot(self) -> tuple[int, str]:
        out = io.StringIO()
        path = f"{self.dir}{os.pathsep}/usr/bin{os.pathsep}/bin"
        with (
            mock.patch.dict(os.environ, {"PATH": path}),
            mock.patch.object(lean_os_superopt, "QEMU_TIMEOUT_S", 1.0),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(out),
        ):
            return boot_roms.main(self.dir), out.getvalue()

    def test_all_roms_boot(self) -> None:
        rc, out = self.boot()
        self.assertEqual(rc, 0, out)
        self.assertIn("11/11", out)

    def test_other_additional_or_no_text_fails(self) -> None:
        for text in ("PMP_OK", "OK\nTRAP", ""):
            with self.subTest(text):
                (self.dir / "boot_baseline.elf").write_text(text, encoding="utf-8")
                rc, out = self.boot()
                self.assertEqual(rc, 1)
                self.assertIn("FAIL  boot_baseline", out)
                self.assertIn("10/11", out)

    def test_missing_image_fails(self) -> None:
        (self.dir / "boot_stage3.elf").unlink()
        rc, out = self.boot()
        self.assertEqual(rc, 1)
        self.assertIn("FAIL  boot_stage3: boot_stage3.elf does not exist", out)

    def test_missing_emulator_fails(self) -> None:
        self.qemu.unlink()
        with mock.patch.object(boot_roms.shutil, "which", return_value=None):
            rc, out = self.boot()
        self.assertEqual(rc, 1)
        self.assertIn("no ROM was booted", out)


if __name__ == "__main__":
    unittest.main()
