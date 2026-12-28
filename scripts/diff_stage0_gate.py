#!/usr/bin/env python3
"""Differential check of the Lean model of the Stage-0 gate against the Rust gate.

Runs `metal/synth/vm-rv64-emu/examples/dump_stage0_corpus.rs` (or reads a saved corpus),
compiles `os/PhysProofOS/Stage0Gate.lean` with plain `lean`, runs a small driver over every
case, and compares the verdicts with the Rust ones.

Regression and fixture cases must agree exactly. A fuzz case may be rejected by Lean where
Rust admits it (Lean stricter), but never admitted by Lean where Rust rejects it (Lean
weaker). When both reject for different reasons, that counts as a failure unless Lean's
reason is only its certificate (`CertificateRejected { .. }`).

    python3 scripts/diff_stage0_gate.py [--fuzz N] [--seed S] [--corpus FILE] [--dry-run]

Standard library only. Exit code 0 means no regression mismatch and no Lean-weaker case.
"""

from __future__ import annotations

import argparse
import collections
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
METAL = REPO / "metal"
OS_DIR = REPO / "os"
GATE_MODULE = "PhysProofOS.Stage0Gate"

FIELDS = (
    "isa_id", "entry_offset", "wcet_cycles", "cap_flags", "arena_base", "arena_size",
    "mmio_base", "mmio_size", "code_base", "monitor_base", "monitor_size",
)

DRIVER = """import PhysProofOS.Stage0Gate

def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10

def parseHex (s : String) : Array Nat := Id.run do
  if s == "-" then return #[]
  let cs := s.toList.toArray
  let mut out : Array Nat := #[]
  for i in [0:cs.size / 2] do
    out := out.push (hexVal cs[2 * i]! * 16 + hexVal cs[2 * i + 1]!)
  return out

def tokens (s : String) : Array String :=
  let step := fun (st : Array String × List Char) (c : Char) =>
    if c == ' ' || c == '\\n' || c == '\\r' then
      (if st.2.isEmpty then st else (st.1.push (String.ofList st.2.reverse), []))
    else (st.1, c :: st.2)
  let st := s.toList.foldl step (#[], [])
  if st.2.isEmpty then st.1 else st.1.push (String.ofList st.2.reverse)

partial def loop (inp out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let fs := tokens line
  if fs.size == 13 then
    let n := fun (i : Nat) => (fs[i]!).toNat!
    let v := PhysProofOS.Stage0Gate.gateVerdictString (n 1) (n 2) (n 3) (n 4) (n 5) (n 6)
      (n 7) (n 8) (n 9) (n 10) (n 11) (parseHex fs[12]!)
    out.putStrLn s!"{fs[0]!} {v}"
  loop inp out

def main : IO Unit := do
  let out ← IO.getStdout
  loop (← IO.getStdin) out
  out.flush
"""


def dump_corpus(fuzz: int, seed: int) -> list[dict]:
    cmd = [
        "cargo", "run", "--release", "-q", "-p", "vm-rv64-emu", "--example", "dump_stage0_corpus",
        "--", "--fuzz", str(fuzz), "--seed", str(seed),
    ]
    out = subprocess.run(cmd, cwd=METAL, check=True, capture_output=True, text=True).stdout
    return json.loads(out)["cases"]


def find_lean() -> str:
    lean = os.environ.get("LEAN") or shutil.which("lean")
    if not lean:
        elan = Path.home() / ".elan" / "bin" / "lean"
        if elan.exists():
            lean = str(elan)
    if not lean:
        sys.exit("lean not found: set LEAN or put lean on PATH")
    # Resolve an elan shim to the toolchain pinned in `os/lean-toolchain`.
    res = subprocess.run([lean, "--print-prefix"], cwd=OS_DIR, capture_output=True, text=True)
    real = Path(res.stdout.strip()) / "bin" / "lean"
    if res.returncode != 0 or not real.exists():
        sys.exit(f"{lean} --print-prefix failed:\n{res.stdout}{res.stderr}")
    return str(real)


def cache_root() -> Path:
    base = os.environ.get("XDG_CACHE_HOME") or str(Path.home() / ".cache")
    root = Path(base) / "physproof-stage0-diff"
    root.mkdir(parents=True, exist_ok=True)
    return root


def local_imports(src: Path) -> list[str]:
    """`PhysProofOS.*` modules imported by `src`."""
    mods = []
    for line in src.read_text().splitlines():
        words = line.split()
        if not words or words[0] in ("/-!", "--"):
            continue
        if words[0] != "import":
            if words[0] not in ("prelude", "module"):
                break
            continue
        mods += [w for w in words[1:] if w.startswith("PhysProofOS.")]
    return mods


def compile_gate(lean: str, build: Path) -> None:
    """Compiles the gate module and the `PhysProofOS` modules it imports, in import order."""
    order: list[str] = []
    seen: set[str] = set()

    def visit(mod: str) -> None:
        if mod in seen:
            return
        seen.add(mod)
        src = OS_DIR / (mod.replace(".", "/") + ".lean")
        if not src.exists():
            sys.exit(f"missing source for {mod}")
        for dep in local_imports(src):
            visit(dep)
        order.append(mod)

    visit(GATE_MODULE)
    env = dict(os.environ, LEAN_PATH=str(build))
    for mod in order:
        rel = mod.replace(".", "/")
        olean = build / f"{rel}.olean"
        olean.parent.mkdir(parents=True, exist_ok=True)
        print(f"compiling {mod}", file=sys.stderr)
        res = subprocess.run(
            [lean, "-o", str(olean), "-i", str(build / f"{rel}.ilean"), str(OS_DIR / f"{rel}.lean")],
            cwd=OS_DIR, env=env, capture_output=True, text=True,
        )
        if res.returncode != 0:
            sys.exit(f"lean failed on {mod}:\n{res.stdout}{res.stderr}")


def run_lean(lean: str, build: Path, cases: list[dict]) -> dict[int, str]:
    driver = build / "driver.lean"
    driver.write_text(DRIVER)
    lines = []
    for i, c in enumerate(cases):
        nums = " ".join(str(c[f]) for f in FIELDS)
        lines.append(f"{i} {nums} {c['text_hex'] or '-'}\n")
    res = subprocess.run(
        [lean, "--run", str(driver)], input="".join(lines), cwd=OS_DIR,
        env=dict(os.environ, LEAN_PATH=str(build)), capture_output=True, text=True,
    )
    if res.returncode != 0:
        sys.exit(f"driver failed:\n{res.stdout}{res.stderr}")
    verdicts: dict[int, str] = {}
    for line in res.stdout.splitlines():
        idx, _, verdict = line.partition(" ")
        if idx.isdigit():
            verdicts[int(idx)] = verdict.strip()
    missing = [i for i in range(len(cases)) if i not in verdicts]
    if missing:
        sys.exit(f"driver printed no verdict for {len(missing)} cases, first {cases[missing[0]]['name']}")
    return verdicts


def compare(cases: list[dict], lean: dict[int, str]) -> int:
    exact_total = exact_agree = 0
    tally: collections.Counter[str] = collections.Counter()
    failures: list[str] = []
    stricter: list[str] = []
    for i, c in enumerate(cases):
        rust, got = c["rust"], lean[i]
        if c["kind"] in ("regression", "fixture"):
            exact_total += 1
            if rust == got:
                exact_agree += 1
            else:
                failures.append(f"MISMATCH {c['name']}: rust {rust} | lean {got}")
            continue
        if rust == got:
            tally["agree"] += 1
        elif rust == "Ok":
            tally["lean-stricter"] += 1
            stricter.append(f"stricter {c['name']}: rust Ok | lean {got}")
        elif got == "Ok":
            tally["lean-weaker"] += 1
            failures.append(f"LEAN-WEAKER {c['name']}: rust {rust} | lean Ok")
        elif got.startswith("CertificateRejected"):
            tally["both-reject-certificate"] += 1
        else:
            tally["both-reject-different"] += 1
            failures.append(f"DIFFERENT-REASON {c['name']}: rust {rust} | lean {got}")
    for s in stricter:
        print(s)
    for f in failures:
        print(f)
    fuzz_total = sum(tally.values())
    print(
        f"regression: {exact_agree}/{exact_total} agree; fuzz: {tally['agree']}/{fuzz_total} agree, "
        f"{tally['lean-stricter']} lean-stricter, {tally['lean-weaker']} lean-weaker, "
        f"{tally['both-reject-different']} both-reject-different-reason, "
        f"{tally['both-reject-certificate']} both-reject-certificate-only"
    )
    return 1 if failures else 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--fuzz", type=int, default=2000, help="number of fuzz programs (default 2000)")
    ap.add_argument("--seed", type=int, default=1, help="fuzz seed (default 1)")
    ap.add_argument("--corpus", type=Path, help="read a saved corpus instead of running the dumper")
    ap.add_argument("--save-corpus", type=Path, help="also write the corpus to this file")
    ap.add_argument("--dry-run", action="store_true", help="only build the corpus and print counts")
    ap.add_argument("--keep", action="store_true", help="keep the build directory")
    args = ap.parse_args()

    if args.corpus:
        cases = json.loads(args.corpus.read_text())["cases"]
    else:
        cases = dump_corpus(args.fuzz, args.seed)
    if args.save_corpus:
        args.save_corpus.write_text(json.dumps({"cases": cases}))

    kinds = collections.Counter(c["kind"] for c in cases)
    oks = collections.Counter(c["kind"] for c in cases if c["rust"] == "Ok")
    counts = ", ".join(f"{k} {kinds[k]} ({oks[k]} Ok)" for k in ("regression", "fixture", "fuzz"))
    print(f"corpus: {counts}")
    if args.dry_run:
        return 0

    lean = find_lean()
    build = Path(tempfile.mkdtemp(prefix="run-", dir=cache_root()))
    try:
        compile_gate(lean, build)
        verdicts = run_lean(lean, build, cases)
        return compare(cases, verdicts)
    finally:
        if args.keep:
            print(f"build directory kept: {build}", file=sys.stderr)
        else:
            shutil.rmtree(build, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
