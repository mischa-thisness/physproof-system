#!/usr/bin/env python3
"""Unit tests for the evidence behind metal-status.json (record_evidence, qemu_boots, build_metal_status)."""
from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[2] / "scripts"))
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import build_metal_status as bms  # noqa: E402
import check_trust_surface  # noqa: E402
import qemu_boots  # noqa: E402
import record_evidence as rec  # noqa: E402

# Shortened output of `cargo test --workspace --release` with cargo 1.100.
CARGO_OUTPUT = """\
   Compiling metal-smt v0.1.0
    Finished `release` profile [optimized] target(s) in 9.12s
     Running unittests src/lib.rs (target/release/build/stage0-lrat-check/d0a32bc9b2dac50a/out/stage0_lrat_check-d0a32bc9b2dac50a)

running 1 test
test vmp::tests::crc32_vector ... ok

test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

     Running tests/lrat_checker.rs (target/release/deps/lrat_checker-ce855d76bea0a5e3)

running 2 tests
test accepts_valid ... ok
test rejects_empty - should panic ... ok

test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s

   Doc-tests stage0_lrat_check

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
"""


class EvidenceDirCase(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.dir = pathlib.Path(tmp.name)
        self.source = {"commit": "a" * 40, "local_changes_sha256": None}
        patch = mock.patch.object(rec, "source_state", lambda: dict(self.source))
        patch.start()
        self.addCleanup(patch.stop)


class RecordTests(EvidenceDirCase):
    def run_quietly(self, *command: str) -> tuple[int, str]:
        out = io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(io.StringIO()):
            rc = rec.run("sample", list(command), self.dir)
        return rc, out.getvalue()

    def test_cargo_output_is_counted_per_test_program(self) -> None:
        targets = rec.parse_cargo_tests(CARGO_OUTPUT)
        self.assertEqual(sorted(targets), ["lrat_checker", "stage0_lrat_check"])
        self.assertEqual(targets["lrat_checker"]["passed"], 2)
        self.assertEqual(targets["lrat_checker"]["passed_tests"], ["accepts_valid", "rejects_empty"])

    def test_coloured_cargo_output_is_understood(self) -> None:
        coloured = CARGO_OUTPUT.replace("     Running", "\x1b[1m\x1b[92m     Running\x1b[0m").replace("ok", "\x1b[32mok\x1b[m")
        self.assertEqual(rec.parse_cargo_tests(coloured), rec.parse_cargo_tests(CARGO_OUTPUT))

    def test_failed_test_program_is_counted_as_failed(self) -> None:
        out = CARGO_OUTPUT.replace("test result: ok. 2 passed; 0 failed", "test result: FAILED. 1 passed; 1 failed")
        self.assertEqual(rec.parse_cargo_tests(out)["lrat_checker"]["failed"], 1)

    def test_exit_code_and_output_are_passed_on(self) -> None:
        rc, out = self.run_quietly(sys.executable, "-c", "print('hello'); raise SystemExit(3)")
        self.assertEqual((rc, out), (3, "hello\n"))
        doc = json.loads((self.dir / "sample.json").read_text(encoding="utf-8"))
        self.assertEqual((doc["exit_code"], doc["source"]), (3, self.source))

    def test_old_result_does_not_survive_a_command_that_cannot_start(self) -> None:
        self.run_quietly(sys.executable, "-c", "pass")
        self.assertEqual(self.run_quietly("no-such-program-here")[0], 127)
        self.assertFalse((self.dir / "sample.json").exists())

    def test_source_changed_while_the_command_ran_leaves_no_result(self) -> None:
        changed = {**self.source, "local_changes_sha256": "b" * 64}
        with mock.patch.object(rec, "source_state", side_effect=[self.source, changed]):
            self.assertEqual(self.run_quietly(sys.executable, "-c", "pass")[0], 0)
        self.assertFalse((self.dir / "sample.json").exists())


class SourceStateTests(unittest.TestCase):
    def test_every_kind_of_local_change_counts(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            repo = pathlib.Path(tmp)
            env = {f"GIT_{who}_{what}": "t" for who in ("AUTHOR", "COMMITTER") for what in ("NAME", "EMAIL")}
            git = lambda *args: subprocess.run(["git", "-C", tmp, *args], check=True, capture_output=True, env={**os.environ, **env})  # noqa: E731
            git("init", "-q")
            (repo / ".gitignore").write_text("target/\n", encoding="utf-8")
            (repo / "lib.rs").write_text("1", encoding="utf-8")
            git("add", ".")
            git("-c", "commit.gpgsign=false", "commit", "-q", "-m", "x")
            with mock.patch.object(rec, "METAL_ROOT", repo):
                (repo / "target").mkdir()
                (repo / "target" / "out").write_text("ignored", encoding="utf-8")
                clean = rec.source_state()
                self.assertRegex(clean["commit"], r"^[0-9a-f]{40}$")
                self.assertIsNone(clean["local_changes_sha256"])
                states = [clean]
                for name, text in (("new_test.rs", "1"), ("new_test.rs", "2"), ("lib.rs", "2")):
                    (repo / name).write_text(text, encoding="utf-8")
                    states.append(rec.source_state())
        self.assertEqual(len({s["local_changes_sha256"] for s in states}), 4, states)


class StatusTests(EvidenceDirCase):
    CARGO_TARGETS = (
        "pcbm_auth", "pcbm_rv64_vertical_slice", "vmp_binding", "lrat_checker", "bdag_suite", "edag_suite",
        "noetheron_mutant_kill_40", "smt_suite", "vm_trace_learn", "lstar_suite", "vmt_format",
    )

    def test_the_required_test_programs_exist(self) -> None:
        """A gate that asks for a test program that was moved or is empty would stay `not_run` for good."""
        metal = pathlib.Path(bms.__file__).resolve().parents[1]
        for name in self.CARGO_TARGETS:
            files = [*metal.glob(f"*/*/tests/{name}.rs"), *metal.glob(f"*/{name.replace('_', '-')}/src/**/*.rs")]
            self.assertTrue(any("#[test]" in path.read_text(encoding="utf-8") for path in files), name)

    def write_cargo(self, exit_code: int = 0, **counts: tuple[int, int]) -> None:
        tests = {
            name: {"passed": p, "failed": f, "ignored": 0, "passed_tests": []}
            for name, (p, f) in ({t: (2, 0) for t in self.CARGO_TARGETS} | counts).items()
        }
        tests["noetheron_mutant_kill_40"]["passed_tests"] = ["kills_40_of_40_cmos0_bdag_and_edag_mutants"]
        rec.write_evidence("cargo-test", {"command": "cargo test", "exit_code": exit_code, "cargo_tests": tests}, self.dir)

    def write_boots(self, **status: str) -> None:
        boots = {n: {"status": status.get(n.replace("-", "_"), "pass"), "missing": [], "errors": []} for n in bms.RV64_BOOTS}
        rc = 0 if all(b["status"] == "pass" for b in boots.values()) else 1
        rec.write_evidence(bms.QEMU_EVIDENCE, {"command": "qemu", "exit_code": rc, "boots": boots}, self.dir)

    def build(self) -> dict:
        return bms.build_metal_status(evidence_dir=self.dir)

    def subsystem(self, doc: dict, ident: str) -> str:
        return next(s["status"] for s in doc["subsystems"] if s["id"] == ident)

    def test_without_evidence_nothing_passes(self) -> None:
        doc = self.build()
        self.assertEqual(set(doc["gates"].values()), {"not_run"})
        self.assertEqual({s["status"] for s in doc["subsystems"]}, {"not_run", "experimental"})
        self.assertEqual(doc["isas"][0]["status"], "not_run")
        self.assertNotIn("noetheron_mutants_killed", doc["metrics"])

    def test_evidence_makes_exactly_its_own_gates_pass(self) -> None:
        self.write_cargo()
        self.write_boots()
        doc = self.build()
        self.assertEqual(doc["gates"]["lrat"], "pass")
        self.assertEqual(doc["gate_evidence"]["lrat"], "vmp_binding: 2 passed; lrat_checker: 2 passed")
        self.assertEqual(doc["gates"]["qemu_boot"], "pass")
        self.assertEqual(doc["isas"][0]["status"], "pass")
        self.assertEqual(self.subsystem(doc, "metal-smt"), "pass")
        self.assertEqual(doc["metrics"]["noetheron_mutants_killed"], 40)
        self.assertEqual(doc["metrics"]["cargo_tests_passed"], 22)
        for gate in ("build", "lean_nanoda", "attest"):  # no result of build-stage0, no Lean, no signature
            self.assertEqual(doc["gates"][gate], "not_run", gate)

    def test_evidence_for_other_source_is_not_used(self) -> None:
        self.write_cargo()
        for other in ({"commit": "b" * 40, "local_changes_sha256": None}, {"commit": "a" * 40, "local_changes_sha256": "c" * 64}):
            with self.subTest(source=other):
                self.source = other
                doc = self.build()
                self.assertEqual(doc["gates"]["lrat"], "not_run")
                self.assertIn("other source", doc["gate_evidence"]["lrat"])

    def test_failures_are_reported_as_failures(self) -> None:
        self.write_cargo(exit_code=101, lrat_checker=(1, 1))
        self.write_boots(vm_stage0_flight="fail")
        doc = self.build()
        self.assertEqual(doc["gates"]["lrat"], "fail")
        self.assertEqual(doc["gates"]["build"], "fail")
        self.assertEqual(doc["gates"]["qemu_boot"], "fail")
        self.assertEqual(doc["isas"][0]["status"], "fail")

    def test_test_program_without_tests_is_not_run(self) -> None:
        self.write_cargo(lrat_checker=(0, 0))
        self.assertEqual(self.build()["gates"]["lrat"], "not_run")

    def test_fuzz_gate_needs_a_fuzz_test(self) -> None:
        self.write_cargo(gate_fuzz=(3, 0))
        ev = bms.Evidence(self.dir, self.source)
        crate = self.dir / "crate"
        (crate / "tests").mkdir(parents=True)
        self.assertEqual(ev.fuzz_tests(crate)[0], "not_run")
        (crate / "tests" / "gate_fuzz.rs").write_text("", encoding="utf-8")
        self.assertEqual(ev.fuzz_tests(crate), ("pass", "gate_fuzz: 3 passed"))
        (crate / "tests" / "other_fuzz.rs").write_text("", encoding="utf-8")
        self.assertEqual(ev.fuzz_tests(crate)[0], "not_run")

    def test_recorded_numbers_are_labelled_and_in_their_receipt(self) -> None:
        doc = self.build()
        entry = doc["recorded_metrics"]["smt_fuzz_total"]
        self.assertEqual((entry["value"], entry["recorded"]), (100000, True))
        self.assertTrue((bms.REPO_ROOT / entry["receipt"]).is_file())
        self.assertNotIn("smt_fuzz_total", doc["metrics"])
        shown = [row["metric"] for row in doc["subsystems"] if "recorded" in row["metric"]]
        self.assertEqual(len(shown), 2)
        for text in shown:
            self.assertRegex(text, r"recorded \d{4}-\d\d-\d\d: ")
        wrong = {"smt_fuzz_total": (200_000, bms.RECORDED_METRICS["smt_fuzz_total"][1])}
        with mock.patch.object(bms, "RECORDED_METRICS", wrong), self.assertRaises(ValueError):
            self.build()

    def test_external_dependencies_are_counted(self) -> None:
        crate = self.dir / "tcb" / "x"
        crate.mkdir(parents=True)
        (self.dir / "Cargo.toml").write_text("[workspace]\n", encoding="utf-8")
        (crate / "Cargo.toml").write_text(
            '[dependencies]\na = { path = "../a" }\nxpath = "1"\n[dependencies.serde]\nversion = "1"\n'
            "[target.'cfg(unix)'.dev-dependencies]\nlibc = { version = \"1\" }\n",
            encoding="utf-8",
        )
        self.assertEqual(bms.count_external_deps(self.dir), 3)

    def test_lines_of_code_are_counted_in_the_files(self) -> None:
        tcb = bms.REPO_ROOT / "metal" / "tcb"
        sources = [f for crate in ("noetheron-core-bdag", "noetheron-ext-edag") for f in (tcb / crate / "src").rglob("*.rs")]
        lines = sum(f.read_bytes().count(b"\n") for f in sources)
        doc = self.build()
        self.assertEqual(doc["metrics"]["noetheron_tcb_loc"], lines)
        metric = next(s["metric"] for s in doc["subsystems"] if s["id"] == "noetheron-sidecar")
        self.assertEqual(metric.split(" · ")[0], f"{lines:,} LOC")

    def test_every_number_comes_from_the_tree(self) -> None:
        """A made-up tree in which each number is another one, so a number typed into the script gives itself away."""
        metal = self.dir / "metal"

        def add(path: str, text: str) -> None:
            (metal / path).parent.mkdir(parents=True, exist_ok=True)
            (metal / path).write_text(text, encoding="utf-8")

        add("Cargo.toml", "[workspace]\n")
        sizes = {}
        for n, (isa, group, name) in enumerate(
            (("rv64gc", "tcb", "rv64"), ("aarch64", "experimental", "aarch64"), ("x86_64", "experimental", "x86_64")), start=1
        ):
            sizes[isa] = {"rom_bytes": n, "text_bytes": 10 * n, "proof_bytes": 100 * n, "pcbm_bytes": 1000 * n}
            stage0 = "vm-stage0" if name == "rv64" else f"vm-stage0-{name}"
            add(f"{group}/{stage0}/build/stage0-{name}.bin", "x" * n)
            add(f"{group}/vm-isa-{name}/Cargo.toml", '[dependencies]\nserde = "1"\nlibc = "1"\n')
            add(
                f"{group}/vm-isa-{name}/src/lib.rs",
                f"pub const KERNEL_TEXT_SIZE: usize = {10 * n};\n"
                f"pub const KERNEL_VMP_PROOF_SIZE: usize = {100 * n};\n"
                f"pub const KERNEL_VMP_PCBM_SIZE: usize = {1000 * n};\n",
            )
        add("tcb/stage0-lrat-check/src/lib.rs", "//\n" * 5 + "mod a;\nmod b;\n")
        add("tcb/noetheron-core-bdag/src/lib.rs", "//\n" * 8)

        doc = bms.build_metal_status(metal_root=metal, evidence_dir=self.dir)
        self.assertEqual((doc["crate_count"], doc["external_deps"]), (3, 6))
        self.assertEqual({isa["id"]: {key: isa[key] for key in sizes[isa["id"]]} for isa in doc["isas"]}, sizes)
        self.assertEqual(
            doc["metrics"],
            {
                "crates": 3,
                "stage0_tcb_verifier_sloc": 5,
                "stage0_tcb_sloc_ceiling": check_trust_surface.STAGE0_TCB_SLOC_CEILING,
                "stage0_tcb_by_crate": {"vm-pcbm-format": 0, "vm-pcbm-auth": 0, "stage0-lrat-check": 2, "vm-isa-rv64": 3, "vm-stage0": 0},
                "rv64_pcbm_bytes": 1000,
                "aarch64_pcbm_bytes": 2000,
                "x86_64_pcbm_bytes": 3000,
                "noetheron_tcb_loc": 8,
            },
        )
        metrics = {s["id"]: s["metric"] for s in doc["subsystems"]}
        for ident, start in {
            "stage0-lrat-check": "0 heap · 7 LOC · ",
            "noetheron-sidecar": "8 LOC · ",
            "rv64-stage0": "5/2,500 SLOC TCB · 1 B ROM · 1000 B .pcbm · ",
            "aarch64-stage0": "2 B ROM · 2000 B UART .pcbm · ",
            "x86_64-stage0": "3 B ROM · 3000 B .pcbm · ",
        }.items():
            self.assertTrue(metrics[ident].startswith(start), metrics[ident])
        texts = " ".join(s["layer"] + " " + s["proof_surface"] for s in doc["subsystems"])
        self.assertNotRegex(texts, r"(?i)\d+ (axioms|floats|external deps|mutants)|\d+-insn")

    def test_self_test(self) -> None:
        with contextlib.redirect_stdout(io.StringIO()):
            bms.run_self_test()


@unittest.skipIf(os.name == "nt", "the fake emulator is a shell script")
class QemuBootTests(EvidenceDirCase):
    def run_boots(
        self, uart: str, *, install: bool = True, tail: str = "", dep_info=lambda image: f"{image}: {__file__}\n"
    ) -> tuple[int, dict | None]:
        """Boot all images with an emulator that prints `uart`; returns the exit code and the evidence."""
        bin_dir, images = self.dir / "bin", self.dir / "images"
        bin_dir.mkdir()
        images.mkdir()
        for name in qemu_boots.RV64_BOOTS:
            if dep_info:
                (images / f"{name}.d").write_text(dep_info(images / name), encoding="utf-8")
            (images / name).write_bytes(b"\x7fELF")
        if install:
            fake = bin_dir / qemu_boots.QEMU
            fake.write_text(f"#!/bin/sh\ncat <<'EOF'\n{uart}\nEOF\n{tail}\n", encoding="utf-8")
            fake.chmod(fake.stat().st_mode | stat.S_IXUSR)
        path = f"{bin_dir}{os.pathsep}/usr/bin{os.pathsep}/bin" if install else str(bin_dir)
        with mock.patch.dict(os.environ, {"PATH": path}), contextlib.redirect_stdout(io.StringIO()):
            with contextlib.redirect_stderr(io.StringIO()):
                rc = qemu_boots.main({name: images / name for name in qemu_boots.RV64_BOOTS}, self.dir, timeout_s=0.5)
        evidence = self.dir / f"{qemu_boots.EVIDENCE_NAME}.json"
        return rc, json.loads(evidence.read_text(encoding="utf-8")) if evidence.exists() else None

    ALL_TOKENS = "\n".join(tok for toks in qemu_boots.RV64_BOOTS.values() for tok in toks)

    def test_all_tokens(self) -> None:
        rc, doc = self.run_boots(self.ALL_TOKENS)
        self.assertEqual(rc, 0)
        self.assertEqual({b["status"] for b in doc["boots"].values()}, {"pass"})

    def test_output_before_the_time_limit_counts(self) -> None:
        self.assertEqual(self.run_boots(self.ALL_TOKENS, tail="exec sleep 5")[0], 0)

    def test_missing_token_fails(self) -> None:
        rc, doc = self.run_boots(self.ALL_TOKENS.replace("FLIGHT_CONVERGED_OK", "XFLIGHT_CONVERGED_OK"))
        self.assertEqual(rc, 1)
        self.assertEqual(doc["boots"]["vm-stage0-flight"]["missing"], ["FLIGHT_CONVERGED_OK"])
        self.assertEqual(doc["boots"]["vm-stage0"]["status"], "pass")

    def test_failure_message_fails(self) -> None:
        rc, doc = self.run_boots(self.ALL_TOKENS + "\nSTAGE0_TRAP_FAULT")
        self.assertEqual(rc, 1)
        self.assertEqual(doc["boots"]["vm-stage0"]["errors"], ["STAGE0_TRAP_FAULT"])

    def test_image_older_than_its_source_is_not_booted(self) -> None:
        source = self.dir / "my source.rs"
        dep_info = lambda image: f"{image}: {__file__} {str(source).replace(' ', chr(92) + ' ')}\n"  # noqa: E731
        source.write_text("1", encoding="utf-8")
        os.utime(source, ns=(0, 0))
        self.assertEqual(self.run_boots(self.ALL_TOKENS, dep_info=dep_info)[0], 0)
        image = self.dir / "images" / "vm-stage0"
        self.assertEqual(qemu_boots.newer_sources(image), [])
        os.utime(source, ns=(0, image.stat().st_mtime_ns + 1))
        self.assertEqual(qemu_boots.newer_sources(image), [str(source)])

    def test_image_without_a_source_list_is_not_booted(self) -> None:
        self.assertEqual(self.run_boots(self.ALL_TOKENS, dep_info=None), (1, None))

    def test_without_qemu_there_is_no_evidence(self) -> None:
        self.assertEqual(self.run_boots("", install=False), (1, None))


if __name__ == "__main__":
    unittest.main()
