"""Arithmetic gate: do numbers in a proof file mean what the kernel assumes?

`nanoda_lib` computes `Nat.add`, `Nat.mul` and twelve other functions itself, by name. It never compares
them with the definitions in the file. A file that says `Nat.add n m := 0` therefore proves `0 = 2` with
zero axioms, in the native verifier and in the browser alike. The signature gate cannot see this, because
the redefinition sits in the proof and not in the statement.

`kernel_primitives.py` writes up to three texts for each closure, and the native verifier judges them:
  1. the defining equations of these functions, under other names, so that nothing is computed natively;
  2. the expansion of string literals, if there are any;
  3. the closure itself, in which every function without such equations (`Nat.gcd`, `Nat.land`, ...) has
     another name, so that the kernel has to use the definition in the file.

`kernel_primitives.py` is an unchanged copy of `guards/kernel_primitives.py` in `physproof-forge` (commit
28ecd7b), where its tests and mutants are. Change it there first.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import os
import pathlib
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from typing import Any

import kernel_primitives as kp

KERNEL_TIMEOUT_S = 120  # on a desktop, the slowest closure of 2026-12-22 took 7 s


class ArithmeticGateError(RuntimeError):
    """A closure was refused, or the gate did not notice a forgery."""


def _judge(text: str, target: str, tier: str, verifier: pathlib.Path) -> None:
    """Raise unless the native verifier accepts every declaration in `text` and `target` is one of the proofs."""
    with tempfile.TemporaryDirectory(prefix="arithmetic-gate-") as td:
        path = pathlib.Path(td) / "closure.ndjson"
        path.write_text(text, encoding="utf-8", newline="\n")
        try:
            proc = subprocess.run(
                [str(verifier), "--input", str(path), "--target", target],
                capture_output=True,
                encoding="utf-8",
                timeout=KERNEL_TIMEOUT_S,
            )
        except subprocess.TimeoutExpired:
            raise ArithmeticGateError(f"no answer in {KERNEL_TIMEOUT_S} s") from None
    if proc.returncode != 0:  # a wrong proof makes the kernel panic
        raise ArithmeticGateError(" ".join((proc.stderr or proc.stdout).split())[:300])
    report = json.loads(proc.stdout)
    if not (report["ok"] and report["target_found"] and report["target_is_proof"]):
        raise ArithmeticGateError(f"{target} is not proved: {report['error']}")
    if tier == "zero_axiom" and report["axioms"]:
        raise ArithmeticGateError(f"{target} needs axioms: {report['axioms']}")


def check_text(text: str, decl: str, tier: str, verifier: pathlib.Path) -> kp.PrimitiveAudit:
    """Raise unless the closure proves `decl` without relying on arithmetic that it may have redefined."""
    audit = kp.prepare_primitive_audit(text)
    if audit.violations:
        raise ArithmeticGateError("; ".join(audit.violations))
    parts = []
    if audit.audit_text:
        equations = f"the equations of {', '.join(audit.law_checked)}"
        parts.append((equations, audit.audit_text, audit.audit_targets[-1], "zero_axiom"))
    if audit.string_text:
        parts.append(("the string functions", audit.string_text, audit.string_targets[-1], tier))
    slow = f" without native {', '.join(audit.deaccelerated)}" if audit.deaccelerated else ""
    parts.append((f"the proof{slow}", audit.kernel_text, decl, tier))
    for what, part, target, allowed in parts:
        try:
            _judge(part, target, allowed, verifier)
        except ArithmeticGateError as exc:
            raise ArithmeticGateError(f"the kernel does not confirm {what}: {exc}") from exc
    return audit


def check_closure(gz_path: pathlib.Path, decl: str, tier: str, verifier: pathlib.Path) -> dict[str, Any]:
    """Judge one compressed closure. The digest in the result says which bytes were judged."""
    stored = gz_path.read_bytes()
    audit = check_text(gzip.decompress(stored).decode("utf-8"), decl, tier, verifier)
    return {"gz_sha256": hashlib.sha256(stored).hexdigest(), **audit.report()}


def _forge(real: kp._Closure, function: str, result: str) -> str:
    """The `Nat` of a real closure, a `function` that always gives 0, and a proof of 0 = `result`."""
    c = real.extract(real.cone([("Nat",)]), {})

    def define(name: str, typ: int, value: int) -> None:
        me = c.name(kp._name(name))
        record = {"name": me, "all": [me], "levelParams": [], "type": typ, "value": value}
        c.read({"def": {**record, "hints": "abbrev", "safety": "safe"}})

    define(function, c.term("(all n Nat (all m Nat Nat))", {}), c.term("(fun n Nat (fun m Nat Nat.zero))", {}))
    define("one", c.term("Nat", {}), c.expr({"natVal": "1"}))
    # For variables the kernel unfolds the definition, for the numbers 1 and 1 it computes the result itself.
    zero, predicate = "(P Nat.zero)", "(all _ Nat Prop)"
    c.theorem(
        "always_zero",
        f"(all n Nat (all m Nat (all P {predicate} (all _ {zero} (P ({function} n m))))))",
        f"(fun n Nat (fun m Nat (fun P {predicate} (fun h {zero} h))))",
        {},
    )
    c.theorem(
        "forged",
        f"(all P {predicate} (all _ {zero} (P {result})))",
        f"(fun P {predicate} (fun h {zero} (always_zero one one P h)))",
        {},
    )
    return c.text()


def run_self_test(gz_path: pathlib.Path, verifier: pathlib.Path) -> None:
    """Forge two files from a real one. The kernel alone believes both, and the gate must refuse both."""
    real = kp._Closure(kp._parse(gzip.decompress(gz_path.read_bytes()).decode("utf-8")))
    for function, result, reason in (
        ("Nat.add", "(Nat.succ (Nat.succ Nat.zero))", "the equations of Nat.add"),
        ("Nat.gcd", "(Nat.succ Nat.zero)", "the proof without native Nat.gcd"),
    ):
        text = _forge(real, function, result)
        try:
            _judge(text, "forged", "zero_axiom", verifier)
        except ArithmeticGateError as exc:
            raise ArithmeticGateError(f"self-test: the kernel alone refuses a fake {function}, so it tests nothing: {exc}") from exc
        try:
            check_text(text, "forged", "zero_axiom", verifier)
        except ArithmeticGateError as exc:
            if reason not in str(exc):
                raise ArithmeticGateError(f"self-test: a fake {function} was refused for another reason: {exc}") from exc
        else:
            raise ArithmeticGateError(f"self-test: a fake {function} was accepted")


def check_closures(
    tasks: list[tuple[str, pathlib.Path, str, str]], verifier: pathlib.Path
) -> dict[str, dict[str, Any]]:
    """Judge (key, file, declaration, tier) after the self-test. Raise if a single closure is refused.

    Several files at a time: writing the texts takes about ten seconds and 1 GiB for a closure of 20 MiB.
    """
    run_self_test(min((path for _, path, _, _ in tasks), key=lambda p: p.stat().st_size), verifier)
    with ProcessPoolExecutor(max_workers=min(8, os.cpu_count() or 1)) as pool:
        jobs = {key: pool.submit(check_closure, path, decl, tier, verifier) for key, path, decl, tier in tasks}
    refused = [f"{key}: {job.exception()}" for key, job in jobs.items() if job.exception()]
    if refused:
        raise ArithmeticGateError("arithmetic gate REJECTED " + "\n".join(refused))
    return {key: job.result() for key, job in jobs.items()}
