#!/usr/bin/env python3
"""Runs the machine models of this repository on the same programs and compares them step by step.

    lockstep.py run                          the CI run: fixed programs and random ones from a fixed seed
    lockstep.py run --seed 7 --programs 50000
    lockstep.py run --sail PATH              also compare with the simulator of the official Sail model
    lockstep.py roms --sail PATH             run the kernel images of os/build/ to their end and compare every step
    lockstep.py replay FILE                  only the programs in FILE, for example a reported one
    lockstep.py replay FILE --reference NAME=TRACE   also compare a trace from another simulator
    lockstep.py generate FILE                write the programs of the CI run to a file
    lockstep.py faults                       put known faults into copies of the Rust models, one fault at a time in
                                             each copy, and check that the programs of the CI run find each of them

README.md in this directory describes the formats and how to add a simulator.
"""
from __future__ import annotations

import argparse
import os
import shutil
import struct
import subprocess
import sys
import time
from collections import Counter
from collections.abc import Callable
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from pathlib import Path
from queue import SimpleQueue
from threading import Lock

sys.path.insert(0, str(Path(__file__).resolve().parent))

import compare as cmp  # noqa: E402
import sail  # noqa: E402
from faults import FAULTS, Fault  # noqa: E402
from generate import DRAM, Program, directed_programs, parse, random_programs  # noqa: E402
from rv64 import TABLE, WORDS, disassemble  # noqa: E402

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
OUT = REPO / "build" / "check" / "lockstep"
DEVIATIONS = REPO / "isa" / "DEVIATIONS.md"
CRATES = ("scripts/lockstep/twins", "silicon/crates/soc-wasm", "metal/synth/vm-rv64-emu", "metal/tcb/vm-isa-rv64", "metal/tcb/vm-pcbm-format")

CI_SEED = 1
CI_PROGRAMS = 1500
# Programs that a process handles at a time. For the first one the Lean models compare all of memory after
# each step, which is slow. The number is no multiple of 5, so that these programs have every profile.
SHARD = 124
# The fixed programs are divided among so many processes.
FIXED_SHARDS = 8

# What the CI run must have executed, so that a change of the generator cannot make the test empty.
MIN_STEPS = {cmp.ISA_SOC: 200_000, cmp.SOC_TWIN: 230_000, cmp.ISA_VM: 115_000, **dict.fromkeys(cmp.SAIL_PAIRS, 165_000)}
MIN_RETIRED = 10
MIN_TRAPS = 2
TRAPS = [
    # In M-mode the causes 4, 6, 13 and 15 need MPRV, and 12 is not possible.
    *((cause, mode) for cause in (0, 1, 2, 3, 4, 5, 6, 7, 13, 15) for mode in (0, 1, 3)), (12, 0), (12, 1), (8, 0), (9, 1), (11, 3),
]  # fmt: skip

Trace = tuple[list[str], str]  # the lines of the steps, and the last line


# --- models ----------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Models:
    """The command of each producer. When a fault is tested, `twins` is a different program, and `soc-wasm` can take
    the place of a Lean model."""

    lean: str = str(REPO / "silicon" / ".lake" / "build" / "bin" / "lockstep_trace")
    twins: str = str(OUT / "target" / "release" / "lockstep-twins")
    sail: str | None = None
    replaced: str = ""

    @property
    def pairs(self) -> tuple[tuple[str, str], ...]:
        return (*cmp.PAIRS, *cmp.SAIL_PAIRS) if self.sail else cmp.PAIRS

    def trace(self, model: str, programs: Path) -> dict[str, Trace]:
        if model == "sail":
            return sail.Simulator(self.sail).trace(parse(programs.read_text(encoding="utf-8")), programs.parent)
        if model == self.replaced:
            model = "soc-wasm"
        command = [self.lean, model, str(programs), str(SHARD)] if model.startswith("lean-") else [self.twins, model, str(programs)]
        proc = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if proc.returncode != 0:
            raise RuntimeError(f"{model} failed on {programs}: {proc.stderr.strip()[-2000:]}")
        return {name: (steps, end) for name, steps, end in cmp.read_trace(iter(proc.stdout.splitlines()))}


# For the programs with a planted fault. Each one runs until the first difference, so compiling takes far longer than
# running, and optimised code is not worth its time. Overflow checks and assertions stay as the crate sets them.
# A fault can leave a name unused.
FAULT_BUILD = {
    "RUSTFLAGS": "-Awarnings",
    "CARGO_PROFILE_RELEASE_OPT_LEVEL": "0",
    "CARGO_PROFILE_RELEASE_DEBUG": "0",
    "CARGO_INCREMENTAL": "1",
}


def cargo_build(twins: Path, target: Path, **extra: str) -> str:
    env = {**os.environ, "CARGO_TARGET_DIR": str(target), **extra}
    subprocess.run(["cargo", "build", "--release", "--offline", "--quiet"], cwd=twins, env=env, check=True)
    return str(target / "release" / "lockstep-twins")


def build() -> None:
    lake = subprocess.run(["lake", "build", "lockstep_trace"], cwd=REPO / "silicon", stdout=subprocess.PIPE, text=True)
    if lake.returncode != 0:
        raise SystemExit(f"{lake.stdout}\nLOCKSTEP ERROR: `lake build lockstep_trace` failed")
    cargo_build(HERE / "twins", OUT / "target")


# --- running and comparing -------------------------------------------------------------------------


@dataclass
class ShardResult:
    tally: cmp.Tally
    coverage: Counter
    divergences: list[cmp.Divergence]


def write_programs(path: Path, programs: list[Program]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("".join(p.text() for p in programs), encoding="utf-8")
    return path


def run_programs(programs: list[Program], path: Path, models: Models, references: dict[str, dict[str, Trace]] | None = None) -> ShardResult:
    write_programs(path, programs)
    traces = {model: models.trace(model, path) for model in dict.fromkeys(m for pair in models.pairs for m in pair)}
    traces |= references or {}
    result = ShardResult(cmp.Tally(), Counter(), [])
    coverage = cmp.Coverage()
    for program in programs:
        for pair in (*models.pairs, *(("lean-isa", name) for name in references or {})):
            ta, tb = (traces[model].get(program.name) for model in pair)
            if ta is None or tb is None:
                raise RuntimeError(f"{pair[0 if ta is None else 1]} has no trace of program {program.name}")
            divergence = cmp.compare(program, pair, ta, tb, result.tally)
            if divergence:
                result.divergences.append(divergence)
        coverage.add(traces["lean-soc"][program.name][0])
    result.coverage = coverage.counts
    return result


def shards(count: int) -> range:
    """The numbers of the shards for `count` random programs."""
    return range(FIXED_SHARDS - (-count // SHARD))


def shard_programs(seed: int, count: int, shard: int) -> list[Program]:
    """The programs of one shard. The fixed programs come first."""
    if shard < FIXED_SHARDS:
        return directed_programs()[shard::FIXED_SHARDS]
    start = (shard - FIXED_SHARDS) * SHARD
    return random_programs(seed, range(start, min(start + SHARD, count)))


def run_shard(seed: int, count: int, shard: int, models: Models) -> ShardResult:
    path = OUT / "programs" / f"{seed}-{shard}.txt"
    result = run_programs(shard_programs(seed, count, shard), path, models)
    path.unlink()
    return result


def missing_coverage(tally: cmp.Tally, coverage: Counter, pairs: tuple[tuple[str, str], ...] = cmp.PAIRS) -> list[str]:
    names = [*TABLE, "fence", "fence.i", "sfence.vma", "mret", "sret", "wfi"]
    wanted = {name: MIN_RETIRED for name in names if name not in ("ecall", "ebreak")}
    wanted |= {f"trap {cause} in mode {mode}": MIN_TRAPS for cause, mode in TRAPS}
    missing = [f"{name}: {coverage[name]} times instead of {least}" for name, least in wanted.items() if coverage[name] < least]
    missing += [f"{a} and {b}: {tally.steps[a, b]} equal steps instead of {least}" for a, b in pairs if tally.steps[a, b] < (least := MIN_STEPS[a, b])]
    for rule in cmp.RULES:
        for pair in pairs:
            if cmp.SAIL_PAIRS.get(pair, pair) not in rule.pairs:
                continue
            if not tally.rules[pair, rule.explain.__name__]:
                missing.append(f"{pair[0]} and {pair[1]}: no program shows {rule.entry} ({rule.about})")
    return missing


# --- minimising ------------------------------------------------------------------------------------


def minimise(first: cmp.Divergence, check: Callable[[list[Program]], list[cmp.Divergence | None]]) -> cmp.Divergence:
    """A smaller program that differs in the same items or in some of them. Words become `nop` or 0 as long as it does."""
    best = first
    nop = 0x13

    def diverge(programs: list[Program]) -> list[cmp.Divergence | None]:
        return [d if d and set(d.items) <= set(first.items) else None for d in check(programs)]

    def with_words(changed: dict[int, int]) -> Program:
        return Program("minimised", best.step + 1, {a: w for a, w in (best.program.words | changed).items() if w})

    def accept(changes: list[dict[int, int]]) -> None:
        """Apply as many of the changes as possible, in as few runs as possible."""
        nonlocal best
        if not changes:
            return
        merged = {a: w for change in changes for a, w in change.items()}
        found = diverge([with_words(merged)])[0]
        if found:
            best = found
        elif len(changes) > 1:
            middle = len(changes) // 2
            accept(changes[:middle])
            accept(changes[middle:])

    best = diverge([with_words({})])[0] or first
    size = max(1, len(best.program.words) // 2)
    while True:
        for value in (nop, 0):
            addresses = [a for a in sorted(best.program.words) if best.program.words[a] not in (nop, value)]
            chunks = [dict.fromkeys(addresses[i : i + size], value) for i in range(0, len(addresses), size)]
            found = diverge([with_words(chunk) for chunk in chunks]) if chunks else []
            accept([chunk for chunk, divergence in zip(chunks, found) if divergence])
        if size == 1:
            return best
        size = size // 2


def pair_check(models: Models, pair: tuple[str, str]) -> Callable[[list[Program]], list[cmp.Divergence | None]]:
    def check(programs: list[Program]) -> list[cmp.Divergence | None]:
        programs = [Program(f"{p.name}-{n}", p.steps, p.words) for n, p in enumerate(programs)]
        path = write_programs(OUT / "programs" / f"minimise-{os.getpid()}.txt", programs)
        ta, tb = (models.trace(model, path) for model in pair)
        path.unlink()
        return [cmp.compare(p, pair, ta[p.name], tb[p.name], cmp.Tally()) for p in programs]

    return check


def listing(program: Program) -> str:
    words = sorted(program.words.items())
    return "\n".join(f"    {address:x}: {word:08x}  {disassemble(word, address)}" for address, word in words if word != 0x13)


def report(divergence: cmp.Divergence, models: Models | None = None, small: bool = True) -> None:
    print(divergence.report())
    models = models or Models()
    if not small or divergence.pair not in models.pairs:
        return
    smaller = minimise(divergence, pair_check(models, divergence.pair))
    smaller.program.name = f"minimised-{divergence.program.name}"
    path = write_programs(OUT / f"{'-'.join(divergence.pair)}-{divergence.program.name}.txt", [smaller.program])
    print(f"\nA smaller program ({path.relative_to(REPO)}), without its `nop`s:\n{listing(smaller.program)}")
    print(smaller.report())
    print(f"Run it again with: python3 scripts/lockstep/lockstep.py replay {path.relative_to(REPO)}\n")


# --- commands --------------------------------------------------------------------------------------


def summary(tally: cmp.Tally) -> None:
    for (a, b), steps in tally.steps.items():
        print(f"  {a} and {b}: {steps} equal steps")
    for rule in cmp.RULES:
        uses = sum(n for (_, name), n in tally.rules.items() if name == rule.explain.__name__)
        if uses:
            print(f"    {rule.entry}: accepted {uses} times. {rule.about}")


def finish(result: ShardResult, missing: list[str], models: Models) -> int:
    summary(result.tally)
    unknown = cmp.unknown_entries(DEVIATIONS.read_text(encoding="utf-8"))
    for entry in unknown:
        print(f"LOCKSTEP ERROR: a rule refers to {entry}, which isa/DEVIATIONS.md does not have", file=sys.stderr)
    for line in missing:
        print(f"LOCKSTEP ERROR: too little is tested: {line}", file=sys.stderr)
    seen: set[tuple[tuple[str, str], tuple[str, ...]]] = set()
    for divergence in result.divergences:
        kind = (divergence.pair, tuple(divergence.items))
        if kind not in seen and len(seen) < 5:  # one program of each kind is enough to start with
            report(divergence, models)
        seen.add(kind)
    if result.divergences:
        print(f"LOCKSTEP ERROR: {len(result.divergences)} programs show a difference that no rule in compare.py accepts", file=sys.stderr)
    return 1 if unknown or missing or result.divergences else 0


def with_sail(path: Path | None) -> Models:
    if path is None:
        return Models()
    version = sail.Simulator(str(path)).version()
    print(f"sail is version {version} of the simulator of the official Sail model")
    if version != sail.VERSION:
        print(f"The rules in compare.py were written for version {sail.VERSION}")
    return Models(sail=str(path))


def command_run(args: argparse.Namespace) -> int:
    start = time.monotonic()
    models = with_sail(args.sail)
    total = ShardResult(cmp.Tally(), Counter(), [])
    with ProcessPoolExecutor(args.jobs) as pool:
        tasks = [pool.submit(run_shard, args.seed, args.programs, shard, models) for shard in shards(args.programs)]
        for task in as_completed(tasks):
            result = task.result()
            total.tally.steps += result.tally.steps
            total.tally.rules += result.tally.rules
            total.coverage += result.coverage
            total.divergences += result.divergences
    print(f"{args.programs} random programs with seed {args.seed} and the fixed ones, in {time.monotonic() - start:.0f} s:")
    small = args.programs < CI_PROGRAMS
    status = finish(total, [] if small else missing_coverage(total.tally, total.coverage, models.pairs), models)
    if args.coverage:
        for name, count in sorted(total.coverage.items()):
            print(f"  {count:8} {name}")
    if small:
        print(f"NOT RUN: the check of what the programs cover, which needs {CI_PROGRAMS} programs")
    print("LOCKSTEP FAILED" if status else "LOCKSTEP OK: the models agree except for the accepted differences")
    return status


def command_replay(args: argparse.Namespace) -> int:
    programs = parse(args.file.read_text(encoding="utf-8"))
    references = {}
    for item in args.reference:
        name, _, path = item.partition("=")
        with open(path, encoding="utf-8") as lines:
            references[name] = {program: (steps, end) for program, steps, end in cmp.read_trace(lines)}
    models = with_sail(args.sail)
    status = finish(run_programs(programs, OUT / "programs" / f"replay-{os.getpid()}.txt", models, references), [], models)
    print("LOCKSTEP FAILED" if status else "LOCKSTEP OK: the models agree except for the accepted differences")
    return status


ROM_STEPS = 20_000  # more than any image needs


def rom_program(path: Path) -> Program:
    data = path.read_bytes()
    words = struct.unpack(f"<{-(-len(data) // 4)}I", data + bytes(-len(data) % 4))
    return Program(path.stem, ROM_STEPS, {DRAM + 4 * i: word for i, word in enumerate(words) if word})


def command_roms(args: argparse.Namespace) -> int:
    """The images have to agree up to their last instruction, so a rule that ends a comparison is a failure here."""
    images = sorted(args.images or (REPO / "os" / "build").glob("*.bin"))
    if not images:
        raise SystemExit("LOCKSTEP ERROR: os/build/ has no images")
    models = with_sail(args.sail)
    pairs = [pair for pair in models.pairs if pair != cmp.ISA_VM]  # the emulator has no S-mode and no Sv39
    programs = [rom_program(path) for path in images]
    path = write_programs(OUT / "programs" / f"roms-{os.getpid()}.txt", programs)
    traces = {model: models.trace(model, path) for model in dict.fromkeys(m for pair in pairs for m in pair)}
    path.unlink()
    failed = 0
    for program in programs:
        steps, end = traces["lean-isa"][program.name]
        output = bytes(int(item[5:], 16) for line in steps for item in line.split() if item.startswith("uart="))
        problems = [] if end.startswith("end halt") else [f"lean-isa does not reach `wfi`: {end}"]
        for pair in pairs:
            tally = cmp.Tally()
            if divergence := cmp.compare(program, pair, *(traces[model][program.name] for model in pair), tally):
                problems.append(divergence.report())
            elif tally.steps[pair] != len(steps):
                problems.append(f"{pair[0]} and {pair[1]} are compared for {tally.steps[pair]} steps only, up to {[name for _, name in tally.rules]}")
        print(f"{'FAILED' if problems else 'equal '}  {program.name:32} {len(steps):6} steps  {output.decode('ascii', 'replace')!r}")
        print("\n".join(problems), end="\n" if problems else "")
        failed += bool(problems)
    print(f"{len(programs) - failed} of {len(programs)} images behave in the same way in {', '.join(traces)}")
    return 1 if failed else 0


def command_generate(args: argparse.Namespace) -> int:
    write_programs(args.file, [*directed_programs(), *random_programs(args.seed, range(args.programs))])
    return 0


class FaultRunner:
    """Traces of the CI programs, shard by shard, from Lean and from the unchanged Rust models."""

    def __init__(self, seed: int, count: int, directory: Path) -> None:
        self.seed, self.count, self.directory = seed, count, directory
        self.lock = Lock()  # for the two dictionaries
        self.cache: dict[tuple[str, int], dict[str, Trace]] = {}
        self.programs: dict[int, tuple[list[Program], Path]] = {}

    def shard(self, number: int) -> tuple[list[Program], Path]:
        with self.lock:
            if number not in self.programs:
                programs = shard_programs(self.seed, self.count, number)
                self.programs[number] = programs, write_programs(self.directory / f"{number}.txt", programs)
            return self.programs[number]

    def trace(self, model: str, number: int) -> dict[str, Trace]:
        _, path = self.shard(number)
        with self.lock:
            if (model, number) not in self.cache:
                self.cache[model, number] = Models().trace(model, path)
            return self.cache[model, number]

    def find(self, fault: Fault, models: Models) -> cmp.Divergence | None:
        """The first program on which the changed model differs and the unchanged one, in the same place, does not."""
        for number in shards(self.count):
            programs, path = self.shard(number)
            changed, unchanged = models.trace(fault.model, path), self.trace(fault.model, number)
            others = {model: self.trace(model, number) for model in fault.pair if model != fault.place}

            def differ(program: Program, traces: dict[str, Trace]) -> cmp.Divergence | None:
                ta, tb = ((traces if model == fault.place else others[model])[program.name] for model in fault.pair)
                return cmp.compare(program, fault.pair, ta, tb, cmp.Tally())

            for program in programs:
                if (divergence := differ(program, changed)) and differ(program, unchanged) is None:
                    return divergence
        return None


def command_faults(args: argparse.Namespace) -> int:
    copies = OUT / "faults"
    shutil.rmtree(copies, ignore_errors=True)
    jobs = 1 if args.minimise else args.jobs
    free: SimpleQueue[int] = SimpleQueue()  # the numbers of the copies that no thread uses
    for number in range(jobs):
        for crate in CRATES:
            # `copyfile` gives the files a new time stamp, so that Cargo does not reuse the build of another fault.
            shutil.copytree(REPO / crate, copies / f"{number}" / crate, ignore=shutil.ignore_patterns("target"), copy_function=shutil.copyfile)
        free.put(number)
    runner = FaultRunner(args.seed, args.programs, copies / "programs")

    def check(fault: Fault, copy: Path, target: Path) -> tuple[bool, str]:
        """Whether the fault was found, and a line that says where."""
        source = copy / fault.file
        original = source.read_text(encoding="utf-8")
        if original.count(fault.old) != 1:
            return False, f"LOCKSTEP ERROR: the text that the fault `{fault.name}` replaces occurs {original.count(fault.old)} times in {fault.file}"
        source.write_text(original.replace(fault.old, fault.new), encoding="utf-8")
        try:
            models = Models(twins=cargo_build(copy / CRATES[0], target, **FAULT_BUILD), replaced=fault.place if fault.place != fault.model else "")
            divergence = runner.find(fault, models)
        finally:
            source.write_text(original, encoding="utf-8")
        if divergence is None:
            return False, f"NOT FOUND  {fault.name} ({fault.place})"
        if args.minimise:
            report(divergence, models)
        where = f"program {divergence.program.name}, step {divergence.step}, `{cmp.instruction(divergence.lines[0])}`"
        return True, f"found      {fault.name} ({fault.place}): {where}, {', '.join(divergence.items)}"

    def check_in_a_copy(fault: Fault) -> tuple[bool, str]:
        number = free.get()
        try:
            return check(fault, copies / f"{number}", OUT / "faults-target" / f"{number}")
        finally:
            free.put(number)

    selected = [f for f in FAULTS if not args.only or args.only in f.name]
    found = 0
    with ThreadPoolExecutor(jobs) as pool:
        for ok, line in pool.map(check_in_a_copy, selected):
            print(line, flush=True)
            found += ok
    shutil.rmtree(copies)
    print(f"{found} of {len(selected)} faults found by the programs of the CI run")
    return 1 if found < len(selected) or not selected else 0


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    for name, function in (("run", command_run), ("replay", command_replay), ("generate", command_generate), ("faults", command_faults), ("roms", command_roms)):
        sub = commands.add_parser(name)
        sub.set_defaults(function=function)
        if name in ("replay", "generate"):
            sub.add_argument("file", type=Path)
        if name == "roms":
            sub.add_argument("images", nargs="*", type=Path, help="default: every image in os/build/")
        if name not in ("replay", "roms"):
            sub.add_argument("--seed", type=int, default=CI_SEED)
            sub.add_argument("--programs", type=int, default=CI_PROGRAMS, help="number of random programs")
        if name in ("run", "faults"):
            sub.add_argument("--jobs", type=int, default=min(4, os.cpu_count() or 1))
        if name == "run":
            sub.add_argument("--coverage", action="store_true", help="list what the programs have executed")
        if name in ("run", "replay", "roms"):
            sub.add_argument("--sail", type=Path, metavar="PATH", help="the program `sail_riscv_sim`, to compare the Lean models with it as well")
        if name == "replay":
            sub.add_argument("--reference", action="append", default=[], metavar="NAME=TRACE", help="a trace of the same programs from another simulator")
        if name == "faults":
            sub.add_argument("--only", help="only the faults with this text in their name")
            sub.add_argument("--minimise", action="store_true", help="also show a small program for each fault")
    args = parser.parse_args(argv)
    if args.command != "generate":
        build()
    return args.function(args)


if __name__ == "__main__":
    raise SystemExit(main())
