#!/usr/bin/env python3
"""DART map lines and failed QEMU starts in vmt-qemu-capture."""

import contextlib
import io
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "tools" / "vmt-qemu-capture"))
import capture_qemu_trace as cap  # noqa: E402

WRITE_LINE = "1042@1700000000.000100:virtio_mmio_write offset 0x70 value 0x3 size 4\n"


class DartMap(unittest.TestCase):
    def test_physical_address_is_taken_wherever_it_stands(self):
        for line in (
            "DART map iova=0x80200000 pa=0x900000000 size=0x4000",
            "DART map pa=0x900000000 iova=0x80200000 size=0x4000",
            "DART map 0x80200000 -> 0x900000000 (0x4000)",
        ):
            (event,) = cap.parse_m1n1_hypervisor_log(line, 0x2_31C0_0000, 0x8020_0000)
            self.assertEqual(event.value, 0x9_0000_0003, line)


class QemuExitStatus(unittest.TestCase):
    def capture(self, returncode, log):
        def run(cmd, **_kwargs):
            Path(cmd[cmd.index("-D") + 1]).write_text(log, encoding="utf-8")
            if returncode is None:
                raise subprocess.TimeoutExpired(cmd, 1)
            return subprocess.CompletedProcess(cmd, returncode, b"", b"qemu: No machine specified\n")

        err = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(
            cap.shutil, "which", return_value="/fake/qemu"
        ), mock.patch.object(cap.subprocess, "run", run), contextlib.redirect_stderr(
            err
        ), contextlib.redirect_stdout(io.StringIO()):
            out = Path(tmp) / "x.vmt"
            code = cap.main(["--run-qemu", "-o", str(out)])
            return code, out.exists(), err.getvalue()

    def test_failed_start_writes_nothing(self):
        code, written, err = self.capture(1, "")
        self.assertEqual((code, written), (2, False))
        self.assertIn("exited with status 1: qemu: No machine specified", err)

    def test_guest_that_ends_qemu_with_a_status_keeps_its_trace(self):
        code, written, err = self.capture(3, WRITE_LINE)
        self.assertEqual((code, written), (0, True))
        self.assertIn("warning:", err)

    def test_timeout_and_clean_exit_are_no_errors(self):
        for returncode in (None, 0):
            self.assertEqual(self.capture(returncode, WRITE_LINE), (0, True, ""))


if __name__ == "__main__":
    unittest.main()
