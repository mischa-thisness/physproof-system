// Runs programs on the WebAssembly version of the processor and prints one line per instruction, like `core64_tb.cpp` does for
// Verilator: node core64_trace.mjs CORE.wasm PROGRAMS. `core_lockstep.py --wasm` uses it.
import fs from 'node:fs';

const DRAM = 0x80000000n;
const DRAM_BYTES = 65536;
const [FETCH, , EXEC, , , HALTED, TRAP, UNSUPPORTED] = Array(8).keys();
const stopped = (phase) => phase === HALTED || phase === UNSUPPORTED;
const MAX_CYCLES = 68; // of one instruction; between 4 and this there is nothing

const wasi = new Proxy({}, { get: (_, name) => () => { throw new Error(`The core called ${String(name)}.`); } });
const module = new WebAssembly.Module(fs.readFileSync(process.argv[2]));
const core = new WebAssembly.Instance(module, { wasi_snapshot_preview1: wasi }).exports;
core._initialize();

const wires = new Map();
for (let i = core.core_signals() - 1; i >= 0; i--) {
  const bytes = new Uint8Array(core.memory.buffer, core.core_signal_name(i));
  wires.set(Buffer.from(bytes.subarray(0, bytes.indexOf(0))).toString(), i);
}
const wire = (name) => BigInt.asUintN(64, core.core_signal(wires.get(name)));
const CSRS = ['mstatus', 'mtvec', 'mepc', 'mcause', 'mtval', 'satp', 'pmpcfg0', ...Array.from({ length: 8 }, (_, i) => `pmpaddr${i}`),
  'stvec', 'sscratch', 'sepc', 'scause', 'stval', 'mscratch', 'menvcfg', 'senvcfg'];
const registers = () => Array.from({ length: 32 }, (_, i) => BigInt.asUintN(64, core.core_reg(i)));
const dword = (row) => {
  let value = 0n;
  for (let i = 7; i >= 0; i--) value = (value << 8n) | BigInt(core.core_peek(8 * row + i));
  return value;
};
const hex = (value) => value.toString(16);

const out = ['# lockstep trace 1 core64-wasm'];

function run({ name, steps, image }) {
  image.forEach((byte, i) => core.core_poke(i, byte));
  for (let i = 0; i < 32; i++) core.core_set_reg(i, 0n);
  core.core_reset();
  out.push(`program ${name}`);
  let result = 'limit';
  let cycles = 0;
  for (let n = 0; n < steps; n++) {
    const pc = wire('pc_o');
    const priv = wire('priv');
    const before = registers();
    const csrs = CSRS.map(wire);
    let word = '-';
    let stored = [];
    let sent = '';
    let trap = '';
    let cycle = 0;
    do {
      if (core.core_phase() === EXEC) word = hex(wire('ir')).padStart(8, '0');
      if (core.core_phase() === TRAP) trap = ` trap=${wire('cause_o')}:${hex(wire('tval_o'))}`;
      if (core.core_uart() >= 0) sent += ` uart=${hex(core.core_uart())}`;
      if (wire('store')) {
        const rows = new Set([Number((wire('addr') - DRAM) / 8n), Number((wire('last') - DRAM) / 8n)]);
        stored = [...rows].map((row) => [row, dword(row)]);
      }
      core.core_clock(1);
      if (++cycle > MAX_CYCLES) return out.push('end stuck');
    } while (core.core_phase() !== FETCH && !stopped(core.core_phase()));
    cycles += cycle;
    const phase = core.core_phase();
    const usual = phase === UNSUPPORTED ? 1 : word === '-' ? 2 : trap ? 4 : 3;
    if (cycle !== usual && (trap || cycle !== 4) && cycle !== MAX_CYCLES) return out.push('end stuck');
    if (phase === UNSUPPORTED) {
      out.push(`unsupported ${hex(pc)}`);
      result = 'unsupported';
      break;
    }
    let line = `${hex(pc)} ${word} ${priv}${trap}`;
    if (wire('pc_o') !== pc + 4n) line += ` pc=${hex(wire('pc_o'))}`;
    registers().forEach((value, i) => { if (value !== before[i]) line += ` x${i}=${hex(value)}`; });
    for (const [row, old] of stored) if (dword(row) !== old) line += ` [${hex(DRAM + 8n * BigInt(row))}]=${hex(dword(row))}`;
    if (wire('priv') !== priv) line += ` priv=${wire('priv')}`;
    CSRS.forEach((name, i) => { if (wire(name) !== csrs[i]) line += ` ${name}=${hex(wire(name))}`; });
    out.push(line + sent);
    if (phase === HALTED) {
      result = 'halt';
      // A stopped processor must stay as it is.
      const at = wire('pc_o');
      for (let i = 0; i < 3; i++) core.core_clock(1);
      if (core.core_phase() !== phase || wire('pc_o') !== at) result = 'not-stopped';
      break;
    }
  }
  out.push(`end ${result} cycles=${cycles}`);
}

let program = null;
for (const line of fs.readFileSync(process.argv[3], 'utf8').split('\n')) {
  const [first, ...words] = line.trim().split(/\s+/);
  if (!first || first.startsWith('#')) continue;
  if (first === 'program') {
    if (program) run(program);
    program = { name: words[0], steps: Number(words[1]), image: new Uint8Array(DRAM_BYTES) };
    continue;
  }
  const view = new DataView(program.image.buffer);
  words.forEach((word, i) => view.setUint32(Number(BigInt(`0x${first.slice(1)}`) - DRAM) + 4 * i, parseInt(word, 16), true));
}
if (program) run(program);
fs.writeSync(1, `${out.join('\n')}\n`);
