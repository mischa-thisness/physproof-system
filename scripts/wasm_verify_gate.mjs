#!/usr/bin/env node
/**
 * Single-threaded browser-equivalent `kernel.wasm` (`nanoda_lib 0.4.33`) proof verifier
 * and 3-axis resource meter (raw NDJSON bytes, peak 1T Wasm linear memory, 1T verify ms).
 *
 * Runs one isolated `WebAssembly.Instance` per invocation so Wasm linear memory
 * (`exports.memory.buffer.byteLength`) reports the exact deterministic high-water mark
 * and OS memory is reclaimed immediately upon process exit.
 */
import fs from 'node:fs';
import { performance } from 'node:perf_hooks';
import zlib from 'node:zlib';

function parseArgs(argv) {
  const out = { wasm: '', input: '', target: '' };
  for (let i = 2; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--wasm' && i + 1 < argv.length) {
      out.wasm = argv[++i];
    } else if ((a === '--input' || a === '-i') && i + 1 < argv.length) {
      out.input = argv[++i];
    } else if ((a === '--target' || a === '-t') && i + 1 < argv.length) {
      out.target = argv[++i];
    }
  }
  return out;
}

async function main() {
  const args = parseArgs(process.argv);
  if (!args.wasm || !args.input) {
    process.stderr.write(
      'Usage: node scripts/wasm_verify_gate.mjs --wasm <kernel.wasm> --input <proof.ndjson[.gz]> [--target <Decl>]\n'
    );
    process.exit(2);
  }

  const wasmBytes = fs.readFileSync(args.wasm);
  const fileBytes = fs.readFileSync(args.input);
  const isGz =
    args.input.endsWith('.gz') ||
    (fileBytes.length >= 2 && fileBytes[0] === 0x1f && fileBytes[1] === 0x8b);
  const raw = isGz ? zlib.gunzipSync(fileBytes) : fileBytes;

  let progressTicks = 0;
  const { instance } = await WebAssembly.instantiate(wasmBytes, {
    env: {
      on_progress: () => {
        progressTicks += 1;
      },
    },
  });
  const e = instance.exports;
  const tgt = Buffer.from(args.target, 'utf8');
  const pData = e.alloc(raw.length);
  const pTgt = e.alloc(Math.max(1, tgt.length));
  new Uint8Array(e.memory.buffer, pData, raw.length).set(raw);
  if (tgt.length > 0) {
    new Uint8Array(e.memory.buffer, pTgt, tgt.length).set(tgt);
  }

  const t0 = performance.now();
  const packed = e.verify_ndjson(pData, raw.length, pTgt, tgt.length);
  const verifyMs = performance.now() - t0;
  const peakWasmRamBytes = e.memory.buffer.byteLength;

  const outPtr = Number(packed >> 32n);
  const outLen = Number(packed & 0xffffffffn);
  const reportText = Buffer.from(new Uint8Array(e.memory.buffer, outPtr, outLen)).toString('utf8');
  const report = JSON.parse(reportText);

  const result = {
    ...report,
    raw_bytes: raw.length,
    gz_bytes: isGz ? fileBytes.length : null,
    peak_wasm_ram_bytes: peakWasmRamBytes,
    peak_wasm_ram_mb: Number((peakWasmRamBytes / 1_000_000).toFixed(2)),
    peak_wasm_ram_mib: Number((peakWasmRamBytes / 1_048_576).toFixed(2)),
    verify_ms: Number(verifyMs.toFixed(1)),
    progress_ticks: progressTicks,
  };

  process.stdout.write(`${JSON.stringify(result)}\n`);
  if (!result.ok) {
    process.exit(1);
  }
}

main().catch((err) => {
  process.stderr.write(`${err?.stack || err}\n`);
  process.exit(1);
});
