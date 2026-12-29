#!/usr/bin/env python3
"""Boots the real verified Stage-3 kernel ROMs on the printed Verilog `pp_rv64im_clint_core.v` under Verilator
and compares every instruction step in lockstep against `PhysProofISA.Stage3Clint.stepClint`.

    python3 silicon/scripts/core_kernel_verilog.py                     # run all verified kernel scenarios
    python3 silicon/scripts/core_kernel_verilog.py --scenario NAME     # run a single scenario
    python3 silicon/scripts/core_kernel_verilog.py --faults            # verify 100% detection of planted faults
    python3 silicon/scripts/core_kernel_verilog.py --manifest FILE     # use a pre-exported kernel ROM JSON

ROM images and user payloads are exported directly from Lean (`lake exe emit_kernel_roms` in `integration/`)
so there is zero hand-copied hex drift between the verified Lean definitions and the Verilog simulation.
Reuses `silicon/scripts/core_clint_tb.cpp` and `silicon/.lake/build/bin/lockstep_trace lean-clint`.
"""
from __future__ import annotations

import argparse
import collections
import concurrent.futures
import json
import subprocess
import sys
import time
from dataclasses import dataclass
from pathlib import Path

import core_clint_lockstep as clint_ls
import core_lockstep as base

REPO = Path(__file__).resolve().parents[2]
SILICON = REPO / "silicon"
INTEGRATION = REPO / "integration"
RTL = SILICON / "rtl" / "pp_rv64im_clint_core.v"
OUT = REPO / "build" / "check" / "core64_kernel_verilog"
DRAM = 0x8000_0000
DRAM_WORDS = 0x10000 // 4  # 64 KiB = 16,384 32-bit words

# Dirty power-on RAM regions to prove reset-clean kernel boot on hardware:
#   - Vault/scheduler/context page: 0x8000_1000..0x8000_1FFF
#   - Sv39 page-table pages (L2/L1/L0 for Domain A & B): 0x8000_8000..0x8000_DFFF
#   - Unused spare DRAM pages (pages 6, 7, 14, 15): checked untouched after boot!
DIRTY_PT_START = 0x8000_8000
DIRTY_PT_WORDS = 0x6000 // 4
DIRTY_VAULT_START = 0x8000_1000
DIRTY_VAULT_WORDS = 0x1000 // 4
UNUSED_SENTINEL_ADDR = 0x8000_6000
UNUSED_SENTINEL_WORDS = [0xDEADBEEF, 0xCAFEBABE, 0x13572468, 0xA5A55A5A]

# Planted faults (5 RTL mutations + 2 ROM mutations) for `--faults` negative-control validation.
# Every single fault is exercised by the two fault scenarios and must be caught either by lockstep
# mismatch against `stepClint` or by scenario postconditions.
KERNEL_FAULTS: list[tuple[str, str, str, str]] = [
    (
        "rtl",
        "CLINT drops timer interrupt (mtip -> 0)",
        "assign lines = {{ext, clint_mtip}, msip};",
        "assign lines = {{ext, 1'h0}, msip};",
    ),
    (
        "rtl",
        "CLINT mtip inverted (< instead of >=)",
        "assign clint_mtip = (~(clint_mtime < mtimecmp));",
        "assign clint_mtip = (clint_mtime < mtimecmp);",
    ),
    (
        "rtl",
        "mepc saves pc+4 on interrupt (corrupts preempted context)",
        "mepc <= (irq_take ? pc :",
        "mepc <= (irq_take ? (pc + 64'd4) :",
    ),
    (
        "rtl",
        "mscratch drops CSR writes (corrupts round-robin t6 save/restore)",
        "((csr_no == 12'h340) ? csr_new : mscratch)",
        "((csr_no == 12'h340) ? 64'h0 : mscratch)",
    ),
    (
        "rtl",
        "PMP permission dropped on load/store (Vault read bypasses PMP)",
        "assign mem_fault = ((is_load | is_store) & (~(permitted & (in_ram | (is_byte & is_uart)))));",
        "assign mem_fault = ((is_load | is_store) & (~(in_ram | (is_byte & is_uart))));",
    ),
    (
        "rom",
        "ROM corrupts bootStage3RoundRobinRom Vault K1 setup (caught by 0x80001020 memory check)",
        "round_robin",
        "corrupt_k1",
    ),
    (
        "rom",
        "ROM disables MTIE in bootStage3RoundRobinRom (breaks preemption)",
        "round_robin",
        "disable_mtie",
    ),
]


@dataclass(frozen=True)
class ScenarioSpec:
    name: str
    rom_key: str
    dom_a_key: str
    dom_b_key: str
    steps: int
    dirty_ram: bool
    ext_up: int
    ext_down: int
    expected_uart: str | None
    expect_halt: bool
    min_satp_switches: int = 0
    min_mti_irqs: int = 0
    expect_dom_b_umode: bool = False
    expect_mem_u64: tuple[tuple[int, int], ...] = ()
    expect_mem_u8: tuple[tuple[int, int], ...] = ()
    expect_unused_intact: bool = False
    expect_a0_neg1_in_b: bool = False


SCENARIOS: list[ScenarioSpec] = [
    ScenarioSpec(
        name="superopt-demo",
        rom_key="superopt",
        dom_a_key="domA_demo",
        dom_b_key="domB_demo",
        steps=450,
        dirty_ram=False,
        ext_up=0,
        ext_down=0,
        expected_uart="IPC_MAC_REJ_MMU_OK\n",
        expect_halt=True,
        min_satp_switches=1,
        expect_dom_b_umode=True,
        expect_mem_u8=((0x8000_3000, 0xFE), (0x8000_5000, 1)),
    ),
    ScenarioSpec(
        name="preempt-strict-demo-dirty",
        rom_key="preempt_strict",
        dom_a_key="domA_demo",
        dom_b_key="domB_demo",
        steps=9900,
        dirty_ram=True,
        ext_up=40,
        ext_down=160,
        expected_uart="IPC_MAC_REJ_MMU_OK\n",
        expect_halt=True,
        min_satp_switches=1,
        expect_dom_b_umode=True,
        expect_mem_u8=((0x8000_3000, 0xFE), (0x8000_5000, 1)),
        expect_unused_intact=True,
    ),
    ScenarioSpec(
        name="preempt-strict-tampered-rejected",
        rom_key="preempt_strict",
        dom_a_key="sends1",
        dom_b_key="flips",
        steps=9850,
        dirty_ram=True,
        ext_up=0,
        ext_down=0,
        expected_uart="IPC_",
        expect_halt=True,
        min_satp_switches=1,
        expect_dom_b_umode=True,
        expect_unused_intact=True,
        expect_a0_neg1_in_b=True,
    ),
    ScenarioSpec(
        name="preempt-strict-a-loops",
        rom_key="preempt_strict",
        dom_a_key="infinite_loop",
        dom_b_key="domB_demo",
        steps=11500,
        dirty_ram=True,
        ext_up=40,
        ext_down=160,
        expected_uart="REJ_REJ_MMU_OK\n",
        expect_halt=True,
        min_satp_switches=1,
        min_mti_irqs=1,
        expect_dom_b_umode=True,
        expect_unused_intact=True,
    ),
    ScenarioSpec(
        name="roundrobin-multi-switch-witness",
        rom_key="round_robin",
        dom_a_key="rr_witness_A",
        dom_b_key="rr_witness_B",
        steps=40000,
        dirty_ram=True,
        ext_up=40,
        ext_down=160,
        expected_uart="IPC_MAC_OK\n",
        expect_halt=True,
        min_satp_switches=3,
        min_mti_irqs=2,
        expect_dom_b_umode=True,
        expect_mem_u64=(
            (0x8000_1020, 0x1337_0000_0000_05A5),
            (0x8000_3000, 0x1555),
            (0x8000_5000, 1),
        ),
        expect_mem_u8=((0x8000_1000, 0xA5),),
        expect_unused_intact=True,
    ),
    ScenarioSpec(
        name="roundrobin-a-loops-b-runs",
        rom_key="round_robin",
        dom_a_key="infinite_loop",
        dom_b_key="clean_exit",
        steps=12000,
        dirty_ram=True,
        ext_up=0,
        ext_down=0,
        expected_uart="",
        expect_halt=False,
        min_satp_switches=2,
        min_mti_irqs=1,
        expect_dom_b_umode=True,
        expect_unused_intact=True,
    ),
    ScenarioSpec(
        name="roundrobin-bidirectional-loops",
        rom_key="round_robin",
        dom_a_key="infinite_loop",
        dom_b_key="infinite_loop",
        steps=16500,
        dirty_ram=True,
        ext_up=40,
        ext_down=160,
        expected_uart="",
        expect_halt=False,
        min_satp_switches=3,
        min_mti_irqs=3,
        expect_dom_b_umode=True,
        expect_unused_intact=True,
    ),
]


def parse_hex_words(items: list[str]) -> list[int]:
    return [int(w, 16) & 0xFFFF_FFFF for w in items]


def dirty_word(addr: int) -> int:
    """Deterministic non-zero garbage pattern for reset-clean RAM testing."""
    x = ((addr ^ 0x5A5A_A5A5) * 0x45D9F3B) & 0xFFFF_FFFF
    return x if x != 0 else 0xA5A5_5A5A


def build_image_words(
    rom_words: list[int],
    dom_a_words: list[int],
    dom_b_words: list[int],
    dirty_ram: bool,
    dom_a_base: int = 0x8000_2000,
    dom_b_base: int = 0x8000_4000,
) -> dict[int, int]:
    """Assemble sparse 32-bit word map over 64 KiB DRAM (`0x8000_0000..0x8000_FFFF`)."""
    words: dict[int, int] = {}
    if dirty_ram:
        for i in range(DIRTY_VAULT_WORDS):
            a = DIRTY_VAULT_START + 4 * i
            words[a] = dirty_word(a)
        for i in range(DIRTY_PT_WORDS):
            a = DIRTY_PT_START + 4 * i
            words[a] = dirty_word(a)
        for i, w in enumerate(UNUSED_SENTINEL_WORDS):
            words[UNUSED_SENTINEL_ADDR + 4 * i] = w
    for i, w in enumerate(rom_words):
        words[DRAM + 4 * i] = w & 0xFFFF_FFFF
    for i, w in enumerate(dom_a_words):
        words[dom_a_base + 4 * i] = w & 0xFFFF_FFFF
    for i, w in enumerate(dom_b_words):
        words[dom_b_base + 4 * i] = w & 0xFFFF_FFFF
    return words


def format_program_text(name: str, steps: int, words: dict[int, int], ext_up: int = 0, ext_down: int = 0) -> str:
    """Format a DRAM image into the exact text format parsed by `core_clint_tb.cpp` and `lockstep_trace`."""
    lines = [f"program {name} {steps}", f"# ext {ext_up} {ext_down}"]
    addrs = sorted(words)
    i = 0
    while i < len(addrs):
        start = addrs[i]
        chunk = [f"{words[start]:08x}"]
        cur = start
        i += 1
        while i < len(addrs) and addrs[i] == cur + 4 and len(chunk) < 8:
            cur = addrs[i]
            chunk.append(f"{words[cur]:08x}")
            i += 1
        lines.append(f"@{start:08x} " + " ".join(chunk))
    return "\n".join(lines) + "\n"


def mutate_rom(rom_words: list[int], mutation: str) -> list[int]:
    """Return a surgically mutated ROM copy for negative-control testing."""
    out = list(rom_words)
    if mutation == "corrupt_k1":
        # Flip a bit in a non-zero constant instruction in the Vault K1 boot initialization window.
        for idx, w in enumerate(out[:100]):
            # `lui` (opcode 0x37) loading upper bits of STAGE3_WC_K1
            if (w & 0x7F) == 0x37 and idx >= 35:
                out[idx] = w ^ 0x0000_1000
                return out
        raise RuntimeError("corrupt_k1: target instruction not found")
    if mutation == "disable_mtie":
        # Replace `addi rd, x0, 0x80` (used to write `mie := 0x80`) with `addi rd, x0, 0`.
        changed = 0
        for idx, w in enumerate(out):
            if (w & 0xFFF0_707F) == 0x0800_0013:  # addi rd, x0, 0x80
                out[idx] = w & ~0xFFF0_0000
                changed += 1
        if changed == 0:
            raise RuntimeError("disable_mtie: no `addi rd, x0, 0x80` found")
        return out
    raise ValueError(f"unknown ROM mutation: {mutation}")


@dataclass
class TraceSummary:
    name: str
    steps: int
    end: str
    uart_bytes: bytes
    satp_sequence: list[int]
    mti_irqs: int
    dom_b_umode_steps: int
    mem_dwords: dict[int, int]
    saw_a0_neg1_in_b: bool


def analyze_trace(
    name: str,
    lines: list[str],
    end: str,
    init_words: dict[int, int],
    satp_dom_a: int,
    satp_dom_b: int,
) -> TraceSummary:
    """Extract architectural metrics (UART, SATP switches, MTI IRQs, final RAM, halted) from a Verilator trace."""
    mem_dwords: dict[int, int] = {}
    for a, w in init_words.items():
        base_a = a & ~7
        cur = mem_dwords.get(base_a, 0)
        if (a & 4) == 0:
            cur = (cur & 0xFFFF_FFFF_0000_0000) | (w & 0xFFFF_FFFF)
        else:
            cur = (cur & 0x0000_0000_FFFF_FFFF) | ((w & 0xFFFF_FFFF) << 32)
        mem_dwords[base_a] = cur

    uart = bytearray()
    satp = 0
    satp_seq: list[int] = []
    mti_irqs = 0
    dom_b_umode_steps = 0
    saw_a0_neg1_in_b = False

    for line in lines:
        if line.startswith("samples "):
            continue
        parts = line.split()
        if len(parts) < 3:
            continue
        _, word, mode_str, *rest = parts
        mode = int(mode_str)
        fields = dict(f.split("=", 1) for f in rest if "=" in f)
        if mode == 0 and satp == satp_dom_b:
            dom_b_umode_steps += 1
        if word == "irq" and fields.get("code") == "7":
            mti_irqs += 1
        if "uart" in fields:
            uart.append(int(fields["uart"], 16) & 0xFF)
        if "satp" in fields:
            new_satp = int(fields["satp"], 16)
            if new_satp in (satp_dom_a, satp_dom_b) and (not satp_seq or satp_seq[-1] != new_satp):
                satp_seq.append(new_satp)
            satp = new_satp
        for k, v in fields.items():
            if k.startswith("[") and k.endswith("]"):
                addr = int(k[1:-1], 16)
                mem_dwords[addr] = int(v, 16)
        if satp == satp_dom_b and fields.get("x10") == "ffffffffffffffff":
            saw_a0_neg1_in_b = True

    step_count = sum(1 for ln in lines if not ln.startswith("samples "))
    return TraceSummary(
        name=name,
        steps=step_count,
        end=end,
        uart_bytes=bytes(uart),
        satp_sequence=satp_seq,
        mti_irqs=mti_irqs,
        dom_b_umode_steps=dom_b_umode_steps,
        mem_dwords=mem_dwords,
        saw_a0_neg1_in_b=saw_a0_neg1_in_b,
    )


def check_postconditions(spec: ScenarioSpec, summary: TraceSummary) -> list[str]:
    """Verify all architectural postconditions for a scenario on the Verilator trace."""
    errs: list[str] = []
    if spec.expected_uart is not None:
        got_uart = summary.uart_bytes.decode("ascii", errors="replace")
        if got_uart != spec.expected_uart:
            errs.append(f"{spec.name}: UART mismatch: got {got_uart!r}, expected {spec.expected_uart!r}")
    if spec.expect_halt and summary.end != "halt":
        errs.append(f"{spec.name}: expected clean halt (`end halt`), got `end {summary.end}`")
    switches = max(0, len(summary.satp_sequence) - 1)
    if switches < spec.min_satp_switches:
        errs.append(f"{spec.name}: SATP switches={switches} < required {spec.min_satp_switches} (seq={[hex(x) for x in summary.satp_sequence]})")
    if summary.mti_irqs < spec.min_mti_irqs:
        errs.append(f"{spec.name}: hardware CLINT MTI IRQs={summary.mti_irqs} < required {spec.min_mti_irqs}")
    if spec.expect_dom_b_umode and summary.dom_b_umode_steps == 0:
        errs.append(f"{spec.name}: Domain B never executed in U-mode")
    for addr, exp in spec.expect_mem_u64:
        got = summary.mem_dwords.get(addr, 0)
        if got != exp:
            errs.append(f"{spec.name}: mem[{addr:#x}] = {got:#x}, expected {exp:#x}")
    for addr, exp_byte in spec.expect_mem_u8:
        base_a = addr & ~7
        shift = (addr & 7) * 8
        got_byte = (summary.mem_dwords.get(base_a, 0) >> shift) & 0xFF
        if got_byte != exp_byte:
            errs.append(f"{spec.name}: byte[{addr:#x}] = {got_byte:#x}, expected {exp_byte:#x}")
    if spec.expect_unused_intact:
        for i in range(0, len(UNUSED_SENTINEL_WORDS), 2):
            addr = UNUSED_SENTINEL_ADDR + 4 * i
            exp_dw = UNUSED_SENTINEL_WORDS[i] | (UNUSED_SENTINEL_WORDS[i + 1] << 32)
            got_dw = summary.mem_dwords.get(addr, 0)
            if got_dw != exp_dw:
                errs.append(f"{spec.name}: unused RAM [{addr:#x}] clobbered: got {got_dw:#x}, expected {exp_dw:#x}")
    if spec.expect_a0_neg1_in_b and not summary.saw_a0_neg1_in_b:
        errs.append(f"{spec.name}: expected a0 = -1 (0xffffffffffffffff) rejection in Domain B")
    return errs


def export_manifest(out_path: Path) -> dict:
    """Build (if needed) and run `emit_kernel_roms` in `integration/` to export Lean ROMs and payloads."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    exe = INTEGRATION / ".lake" / "build" / "bin" / "emit_kernel_roms"
    if not exe.exists():
        subprocess.run(["lake", "build", "emit_kernel_roms"], cwd=INTEGRATION, check=True)
    res = subprocess.run([str(exe)], cwd=INTEGRATION, check=True, stdout=subprocess.PIPE, text=True)
    data = json.loads(res.stdout)
    out_path.write_text(json.dumps(data, indent=2) + "\n")
    return data


def ensure_lean_tools() -> bool:
    """Ensure `lockstep_trace` and `emit_core64_clint` are built and `pp_rv64im_clint_core.v` is current."""
    return clint_ls.lean_programs()


def _parse_const(consts: dict, key: str) -> int:
    val = consts[key]
    return int(val, 16) if isinstance(val, str) else int(val)


def run_scenarios(
    core_bin: Path,
    manifest: dict,
    specs: list[ScenarioSpec],
    tag: str = "clean",
    rom_override: tuple[str, str] | None = None,
    check_lockstep: bool = True,
) -> tuple[int, list[str], list[TraceSummary]]:
    OUT.mkdir(parents=True, exist_ok=True)
    consts = manifest["constants"]
    dom_a_base = _parse_const(consts, "domA_code_base")
    dom_b_base = _parse_const(consts, "domB_code_base")
    satp_a = _parse_const(consts, "satp_domA")
    satp_b = _parse_const(consts, "satp_domB")

    prog_chunks: list[str] = []
    init_maps: dict[str, dict[int, int]] = {}
    for spec in specs:
        rom_words = parse_hex_words(manifest["roms"][spec.rom_key])
        if rom_override is not None and rom_override[0] == spec.rom_key:
            rom_words = mutate_rom(rom_words, rom_override[1])
        dom_a_words = parse_hex_words(manifest["payloads"][spec.dom_a_key])
        dom_b_words = parse_hex_words(manifest["payloads"][spec.dom_b_key])
        words = build_image_words(rom_words, dom_a_words, dom_b_words, spec.dirty_ram, dom_a_base, dom_b_base)
        init_maps[spec.name] = words
        prog_chunks.append(format_program_text(spec.name, spec.steps, words, spec.ext_up, spec.ext_down))

    prog_path = OUT / f"kernels-{tag}.txt"
    prog_path.write_text("".join(prog_chunks))

    mine = subprocess.run([str(core_bin), str(prog_path)], check=True, stdout=subprocess.PIPE, text=True).stdout

    errors: list[str] = []
    steps = 0
    if check_lockstep:
        samples, names = [], []
        for line in mine.splitlines():
            if line.startswith("program "):
                names.append(line.split()[1])
            elif line.startswith("samples "):
                samples.append(line.split(" ", 1)[1] if " " in line else "")
        smp_path = prog_path.with_name(f"{prog_path.stem}.samples")
        smp_path.write_text("".join(f"{n} {p}\n" for n, p in zip(names, samples, strict=True)))
        model = subprocess.run(
            [str(base.BIN / "lockstep_trace"), "lean-clint", str(prog_path), str(smp_path)],
            check=True,
            stdout=subprocess.PIPE,
            text=True,
        ).stdout
        seen: collections.Counter = collections.Counter()
        steps, ls_errors = clint_ls.compare(mine, model, seen)
        errors.extend(ls_errors)

    summaries: list[TraceSummary] = []
    spec_by_name = {s.name: s for s in specs}
    for name, trace_lines, end in base.traces(mine):
        summary = analyze_trace(name, trace_lines, end, init_maps[name], satp_a, satp_b)
        summaries.append(summary)
        errors.extend(check_postconditions(spec_by_name[name], summary))
        if not check_lockstep:
            steps += summary.steps

    return steps, errors, summaries


def run_faults(manifest: dict, clean_core: Path) -> int:
    source = RTL.read_text()
    # Use the two richest kernel scenarios for fast, decisive fault detection.
    fault_specs = [s for s in SCENARIOS if s.name in ("roundrobin-multi-switch-witness", "preempt-strict-a-loops")]

    def check_one(idx: int) -> str:
        kind, desc, a, b = KERNEL_FAULTS[idx]
        if kind == "rtl":
            assert source.count(a) == 1, f"{desc}: expected 1 match in {RTL}, found {source.count(a)}"
            mut_rtl = OUT / f"kernel_fault_{idx}.v"
            mut_rtl.write_text(source.replace(a, b, 1))
            bin_path = clint_ls.build(mut_rtl, f"kernel_fault_{idx}")
            _, errs, _ = run_scenarios(bin_path, manifest, fault_specs, tag=f"fault{idx}", check_lockstep=True)
            return f"caught ({errs[0].splitlines()[0]})" if errs else ""
        _, errs, _ = run_scenarios(clean_core, manifest, fault_specs, tag=f"fault{idx}", rom_override=(a, b), check_lockstep=False)
        return f"caught ({errs[0].splitlines()[0]})" if errs else ""

    with concurrent.futures.ThreadPoolExecutor(max_workers=min(4, len(KERNEL_FAULTS))) as pool:
        results = list(pool.map(check_one, range(len(KERNEL_FAULTS))))
    for (_, desc, _, _), res in zip(KERNEL_FAULTS, results, strict=True):
        print(f"found: {desc} [{res}]" if res else f"MISSED: {desc}")
    found_n = sum(bool(r) for r in results)
    print(f"{found_n} of {len(KERNEL_FAULTS)} kernel/RTL faults detected")
    return 0 if found_n == len(KERNEL_FAULTS) else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--scenario", action="append", help="Run only named scenario(s)")
    parser.add_argument("--manifest", type=Path, help="Use a pre-exported kernel ROM JSON manifest")
    parser.add_argument("--faults", action="store_true", help="Run planted RTL + ROM negative controls")
    args = parser.parse_args(argv)

    t0 = time.monotonic()
    if not ensure_lean_tools():
        print(f"FAIL: {RTL.relative_to(REPO)} does not match `lake exe emit_core64_clint`")
        return 1

    manifest = json.loads(args.manifest.read_text()) if args.manifest else export_manifest(OUT / "kernel_roms.json")
    core_bin = clint_ls.build(RTL, "obj_kernel")

    if args.faults:
        return run_faults(manifest, core_bin)

    specs = SCENARIOS
    if args.scenario:
        wanted = set(args.scenario)
        specs = [s for s in SCENARIOS if s.name in wanted]
        unknown = wanted - {s.name for s in specs}
        if unknown:
            print(f"ERROR: unknown scenario(s): {sorted(unknown)}", file=sys.stderr)
            return 2

    steps, errors, summaries = run_scenarios(core_bin, manifest, specs, tag="all", check_lockstep=True)
    for s in summaries:
        switches = max(0, len(s.satp_sequence) - 1)
        uart_txt = s.uart_bytes.decode("ascii", errors="replace")
        print(
            f"  [{s.name}] steps={s.steps} end={s.end} satp_switches={switches} "
            f"mti_irqs={s.mti_irqs} domB_U={s.dom_b_umode_steps} uart={uart_txt!r}"
        )
    for err in errors[:10]:
        print(f"ERROR: {err}")
    dt = time.monotonic() - t0
    print(f"{'FAIL' if errors else 'PASS'}: {len(summaries)} kernel scenarios, {steps} lockstep-equal steps, {len(errors)} errors, {dt:.1f} s")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
