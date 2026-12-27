#!/usr/bin/env python3
"""soc_loop.py: which submodules the equivalence check leaves out, and which token opens the live stream."""
from __future__ import annotations

import contextlib
import io
import os
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS_DIR))

import soc_loop as sl  # noqa: E402


class BurstS10Tests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = mock.patch.object(sl, "ROOT", pathlib.Path(tmp.name))
        root.start()
        self.addCleanup(root.stop)

    def test_report_names_blackboxes_that_are_not_compared(self) -> None:
        with (
            mock.patch.object(sl, "find_bin", lambda name, *_: name if name == "yosys" else None),
            mock.patch.object(sl, "run_cmd", lambda *_, **__: (0, "", 0.0)),
        ):
            modules = sl.stage_linux_eda()["yosys_equiv"]["modules"]
        left_out = {mod: res["not_compared"] for mod, res in modules.items() if res["not_compared"]}
        self.assertEqual(left_out, {"pp_q411_mac_tile": ["pp_q411_mul16"]})

    def stream_tokens(self, **tokens: str) -> tuple[list[str], str]:
        sent: list[str] = []
        env = {"PHYSPROOF_LIVE_TOKEN": "", "LIVE_INGEST_TOKEN": "", "PHYSPROOF_SYNC_TOKEN": "", "SYNC_TOKEN": "", **tokens}
        out = io.StringIO()
        with (
            mock.patch.dict(os.environ, env),
            mock.patch.object(sl, "find_bin", lambda *_: "lake"),
            mock.patch.object(sl, "run_cmd", lambda *_, **__: (1, "", 0.0)),  # `lake build` fails, which ends the run
            mock.patch.object(sl, "stream_event", lambda endpoint, room, token, **_: sent.append(token)),
            contextlib.redirect_stdout(out),
            contextlib.redirect_stderr(out),
        ):
            sl.main(["--stream"])
        return sent, out.getvalue()

    def test_sync_token_is_never_sent_to_the_live_stream(self) -> None:
        for name in ("PHYSPROOF_SYNC_TOKEN", "SYNC_TOKEN"):
            with self.subTest(name):
                sent, out = self.stream_tokens(**{name: "sync"})
                self.assertEqual(sent, [])
                self.assertIn("PHYSPROOF_LIVE_TOKEN", out)
        self.assertEqual(self.stream_tokens(PHYSPROOF_LIVE_TOKEN="live", PHYSPROOF_SYNC_TOKEN="sync")[0], ["live"])


if __name__ == "__main__":
    unittest.main()
