#!/usr/bin/env python3
"""Compiles the Verilog of `PhysProofSoC.Core64` to WebAssembly, so that a web page can run the circuit.

    python3 silicon/scripts/core_wasm.py OUT.wasm            then compare it with the ISA model:
    python3 silicon/scripts/core_lockstep.py --wasm OUT.wasm

Yosys translates `rtl/pp_rv64im_core.v` to C++ (`write_cxxrtl`), and clang compiles that with `browser/core64_wasm.cc`. Neither
tool is verified. OUT.json gets the hashes of the Verilog and of the result and the versions of the tools.
Needs the Python package `yowasp-yosys` (the version below), `clang`, `lld` and the WASI libraries (Debian and Ubuntu:
`wasi-libc libc++-18-dev-wasm32 libclang-rt-18-dev-wasm32`). The Yosys 0.33 of Ubuntu 24.04 is too old: its C++ library
shifts negative 64-bit numbers wrongly if the distance is 32 or more, which the comparison with the ISA model shows.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from importlib import metadata, resources
from pathlib import Path

import yowasp_yosys

SILICON = Path(__file__).resolve().parent.parent
RTL = SILICON / "rtl" / "pp_rv64im_core.v"
YOWASP = "0.72.0.0.post1310"


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("out", type=Path)
    out = parser.parse_args().out.resolve()
    if metadata.version("yowasp-yosys") != YOWASP:
        sys.exit(f"needs yowasp-yosys=={YOWASP}")
    runtime = resources.files(yowasp_yosys) / "share" / "include" / "backends" / "cxxrtl" / "runtime"
    with tempfile.TemporaryDirectory() as folder:
        # Relative names, so that the result doesn't depend on where the repository is.
        script = "read_verilog core.v; hierarchy -check -top pp_rv64im_core; write_cxxrtl -header core64_cxxrtl.cc"
        (Path(folder) / "core.v").write_bytes(RTL.read_bytes())
        with contextlib.chdir(folder):
            if yowasp_yosys.run_yosys(["-q", "-p", script]):
                sys.exit("Yosys failed")
        subprocess.run(
            ["clang++-18", "--target=wasm32-wasi", "-mexec-model=reactor", "-std=c++17", "-Os", "-fno-exceptions", "-w", "-I.",
             f"-I{runtime}", str(SILICON / "browser" / "core64_wasm.cc"), "core64_cxxrtl.cc", "-Wl,--strip-all", "-o", str(out)],
            cwd=folder, check=True)  # fmt: skip
    wasm = out.read_bytes()
    clang = subprocess.run(["clang++-18", "--version"], check=True, stdout=subprocess.PIPE, text=True).stdout
    # clang runs Binaryen's wasm-opt if it is installed.
    has_optimizer = shutil.which("wasm-opt")
    optimizer = subprocess.run(["wasm-opt", "--version"], stdout=subprocess.PIPE, text=True).stdout.strip() if has_optimizer else None
    record = {
        "verilog": str(RTL.relative_to(SILICON.parent)),
        "verilog_sha256": hashlib.sha256(RTL.read_bytes()).hexdigest(),
        "wasm_sha256": hashlib.sha256(wasm).hexdigest(),
        "wasm_bytes": len(wasm),
        "yosys": f"yowasp-yosys {YOWASP}",
        "clang": clang.splitlines()[0],
        "wasm_opt": optimizer,
    }
    out.with_suffix(".json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"{out}: {len(wasm)} bytes")


if __name__ == "__main__":
    main()
