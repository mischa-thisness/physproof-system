#!/usr/bin/env python3
"""Generate and check the bytes of the CartPole payload in Lean.

`os/PhysProofOS/CartPoleBytecode.lean` states its theorem about literal lists taken from
`metal/integration/vm-integration/fixtures/cartpole4d_rv64im.pcbm`: the 72 header bytes
(`fixtureHeader`), the 242 instruction words (`cartpoleWords`) and the 66 VMP1 bytes
(`fixtureProof`). Lean recomputes the SHA-256 of the three together. This script reads the
fixture, refuses it unless its size, SHA-256 and `.pcbm` v1 header are the committed ones, and
compares (or rewrites) the generated lists in the Lean file:

    python3 scripts/extract_cartpole_words.py --check    # exit 1 if a Lean list differs
    python3 scripts/extract_cartpole_words.py --write    # rewrite the generated lists
    python3 scripts/extract_cartpole_words.py --self-test

Standard library only.
"""

from __future__ import annotations

import argparse
import hashlib
import struct
import sys
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
FIXTURE = REPO / "metal/integration/vm-integration/fixtures/cartpole4d_rv64im.pcbm"
LEAN = REPO / "os/PhysProofOS/CartPoleBytecode.lean"

SHA256 = "9daaef7f519c263fc6c2c8e3a47ea8b7d05a4d604c7ac19ed032533b9a690b8e"
SIZE = 1106
HEADER = 72
TEXT = 968
PROOF = 66
ARENA_BASE = 0x8003_0000
ARENA_SIZE = 0x0001_0000
NAMES = ("fixtureHeader", "cartpoleWords", "fixtureProof")


def words_of(blob: bytes) -> list[int]:
    if len(blob) != SIZE:
        raise ValueError(f"fixture has {len(blob)} bytes, expected {SIZE}")
    digest = hashlib.sha256(blob).hexdigest()
    if digest != SHA256:
        raise ValueError(f"fixture SHA-256 {digest} differs from {SHA256}")
    magic, version, isa, entry, text_size, proof_size, wcet, caps, arena_base, arena_size = struct.unpack_from(
        "<4sIIIIIIIQQ", blob, 0
    )
    expected = (b"PCBM", 1, 3, 0, TEXT, PROOF, TEXT // 4, 1 << 4, ARENA_BASE, ARENA_SIZE)
    found = (magic, version, isa, entry, text_size, proof_size, wcet, caps, arena_base, arena_size)
    if found != expected:
        raise ValueError(f"unexpected .pcbm header fields {found}")
    return list(struct.unpack(f"<{TEXT // 4}I", blob[HEADER : HEADER + TEXT]))


def blocks_of(blob: bytes) -> dict[str, list[int]]:
    words = words_of(blob)
    return {"fixtureHeader": list(blob[:HEADER]), "cartpoleWords": words, "fixtureProof": list(blob[HEADER + TEXT :])}


def begin(name: str) -> str:
    return f"def {name} : List Nat := ["


def render(name: str, values: list[int]) -> str:
    per_line, width = (8, 8) if name == "cartpoleWords" else (12, 2)
    rows = []
    for i in range(0, len(values), per_line):
        rows.append("  " + ", ".join(f"0x{v:0{width}x}" for v in values[i : i + per_line]))
    return begin(name) + "\n" + ",\n".join(rows) + "]"


def block_span(src: str, name: str) -> tuple[int, int]:
    start = src.find(begin(name))
    if start < 0:
        raise ValueError(f"`{begin(name)}` not found in the Lean file")
    end = src.find("]", start + len(begin(name)))
    if end < 0:
        raise ValueError(f"unterminated list `{name}` in the Lean file")
    return start, end + 1


def parse_block(block: str, name: str) -> list[int]:
    body = block[len(begin(name)) : -1]
    return [int(tok.strip(), 0) for tok in body.replace("\n", " ").split(",") if tok.strip()]


def self_test() -> int:
    blob = FIXTURE.read_bytes()
    blocks = blocks_of(blob)
    words = blocks["cartpoleWords"]
    assert len(words) == 242 and words[-1] == 0x73 and words[0] == 0x40018337
    assert bytes(blocks["fixtureHeader"]) + struct.pack("<242I", *words) + bytes(blocks["fixtureProof"]) == blob
    for name, values in blocks.items():
        assert parse_block(render(name, values), name) == values
    tampered = bytearray(blob)
    tampered[HEADER + 9 * 4 + 3] ^= 0x20
    try:
        words_of(bytes(tampered))
    except ValueError:
        pass
    else:
        raise AssertionError("a tampered fixture was accepted")
    print("extract_cartpole_words self-test: OK")
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--self-test", action="store_true")
    args = ap.parse_args(argv)
    if args.self_test:
        return self_test()
    blocks = blocks_of(FIXTURE.read_bytes())
    src = LEAN.read_text(encoding="utf-8")
    rel = LEAN.relative_to(REPO)
    if args.write:
        for name in NAMES:
            start, end = block_span(src, name)
            src = src[:start] + render(name, blocks[name]) + src[end:]
        LEAN.write_text(src, encoding="utf-8")
        print(f"wrote {', '.join(NAMES)} to {rel}")
        return 0
    bad = [name for name in NAMES if parse_block(src[slice(*block_span(src, name))], name) != blocks[name]]
    if bad:
        print(f"{rel}: {', '.join(bad)} differ from the fixture", file=sys.stderr)
        return 1
    print(f"{rel}: header, 242 words and VMP1 bytes match the fixture (SHA-256 {SHA256[:12]}...)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
