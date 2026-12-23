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
A file that uses these names, `Nat.zero` or `Nat.succ` without declaring `Nat` is refused at once. The kernel
goes by the names alone and takes `Nat.succ Nat.zero` for the number 1 there, too. The same holds for `Bool`.

No look at a file can tell whether the kernel itself works. `check_build` tests it for the one fault we know:
a build that loses count of its variables.

`kernel_primitives.py` is an unchanged copy of `guards/kernel_primitives.py` in `physproof-forge` (commit
63426e5), where its tests and mutants are. Change it there first.
"""
from __future__ import annotations

import gzip
import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from typing import Any

import kernel_primitives as kp

KERNEL_TIMEOUT_S = 120  # on a desktop, the slowest closure of 2026-12-22 took 7 s
# How a kernel stops when it has no number left for a variable: with the words of Rust, or without words in Wasm
OUT_OF_NUMBERS = re.compile("attempt to add with overflow|RuntimeError: unreachable")


class ArithmeticGateError(RuntimeError):
    """A closure was refused, or the gate did not notice a forgery."""


def _judge(text: str, target: str, tier: str, *kernel: str | pathlib.Path) -> None:
    """Raise unless the kernel accepts every declaration in `text` and `target` is one of the proofs.

    `kernel` is the command that starts it: the native verifier, or Node.js with the runner for `kernel.wasm`.
    """
    with tempfile.TemporaryDirectory(prefix="arithmetic-gate-") as td:
        path = pathlib.Path(td) / "closure.ndjson"
        path.write_text(text, encoding="utf-8", newline="\n")
        try:
            proc = subprocess.run(
                [*map(str, kernel), "--input", str(path), "--target", target],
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


def _define(c: kp._Closure, name: str, typ: int, value: int, *level_params: int) -> None:
    me = c.name(kp._name(name))
    record = {"name": me, "all": [me], "levelParams": list(level_params), "type": typ, "value": value}
    c.read({"def": {**record, "hints": "abbrev", "safety": "safe"}})


def _forge(real: kp._Closure, function: str, result: str) -> str:
    """The `Nat` of a real closure, a `function` that always gives 0, and a proof of 0 = `result`."""
    c = real.extract(real.cone([("Nat",)]), {})
    _define(c, function, c.term("(all n Nat (all m Nat Nat))", {}), c.term("(fun n Nat (fun m Nat Nat.zero))", {}))
    _define(c, "one", c.term("Nat", {}), c.expr({"natVal": "1"}))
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


def _forge_without_nat(real: kp._Closure) -> str:
    """A proof of `∀ p, p` in a file that has no `Nat`, only something else called `Nat.zero` and `Nat.succ`.

    `Nat.succ.{0} n` is `Prop` here, and `Nat.succ.{1} n` is `Type`. If n is `Nat.zero`, the kernel reads both as the
    number 1. So `Prop`, which is a type, passes for a proposition, and all elements of a proposition are equal.
    """
    c = real.extract(real.cone([("Nat",)]), {("Nat", *part): ("Other", *part) for part in ((), ("succ",), ("rec",))})
    n, u = c.name(("n",)), c.name(("u",))
    level = c.level({"param": u})

    def for_every_n(kind: str, body: int) -> int:
        return c.expr({kind: {"name": n, "type": c.const("Other"), "body": body, "binderInfo": "default"}})

    typ = for_every_n("forallE", c.expr({"sort": c.level({"succ": level})}))
    _define(c, "Nat.succ", typ, for_every_n("lam", c.expr({"sort": level})), u)
    a_type = c.term("(all n Other (Nat.succ:1 n))", {})
    _define(c, "prop", a_type, c.term("(fun n Other Prop)", {}))
    # Without this detour the kernel would look up the type of the number 1. That is `Nat`, so it would stop.
    _define(c, "PropForAny", a_type, c.term("(fun n Other (Nat.succ:0 n))", {}))
    predicate, true = "(all _ A Prop)", "(all p Prop (all _ p p))"
    c.theorem(
        "all_equal",
        f"(all n Other (all A (PropForAny n) (all a A (all b A (all P {predicate} (all _ (P a) (P b)))))))",
        f"(fun n Other (fun A (PropForAny n) (fun a A (fun b A (fun P {predicate} (fun h (P a) h))))))",
        {},
    )
    c.theorem(
        "forged",
        "(all q Prop q)",
        f"(fun q Prop (all_equal Nat.zero (prop Nat.zero) {true} q (fun p Prop p) (fun p Prop (fun h p h))))",
        {},
    )
    return c.text()


def check_build(name: str, *kernel: str | pathlib.Path) -> None:
    """Raise if this build of the kernel loses count of its variables, because then it accepts a proof of anything.

    `nanoda_lib` numbers open variables with 16 bits and relies on overflow checks. Cargo ignores what a dependency
    says about them, so both crates here ask for them. A binary from before that stays in use until it is deleted.
    """
    text, claim = kp.counting_probe(honest=True)
    try:
        _judge(text, claim, "zero_axiom", *kernel)
    except ArithmeticGateError as exc:
        raise ArithmeticGateError(f"self-test: {name} refuses an honest proof: {exc}") from exc
    text, claim = kp.counting_probe(honest=False)
    try:
        _judge(text, claim, "zero_axiom", *kernel)
    except ArithmeticGateError as exc:
        if not OUT_OF_NUMBERS.search(str(exc)):
            raise ArithmeticGateError(f"self-test: {name} gives no verdict on a forged proof: {exc}") from exc
    else:
        raise ArithmeticGateError(
            f"self-test: {name} accepts a forged proof. {kernel[-1]} was built without overflow checks. "
            "If it is in a `target` folder, delete that folder: the next run builds a new one."
        )


def run_self_test(gz_path: pathlib.Path, verifier: pathlib.Path) -> None:
    """Forge three files from a real one. The kernel alone believes them all, and the gate must refuse them all."""
    real = kp._Closure(kp._parse(gzip.decompress(gz_path.read_bytes()).decode("utf-8")))
    for function, text, reason in (
        ("Nat.add", _forge(real, "Nat.add", "(Nat.succ (Nat.succ Nat.zero))"), "the equations of Nat.add"),
        ("Nat.gcd", _forge(real, "Nat.gcd", "(Nat.succ Nat.zero)"), "the proof without native Nat.gcd"),
        ("Nat.succ", _forge_without_nat(real), "Nat.succ is declared but Nat is not"),
    ):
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
