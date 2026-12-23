#!/usr/bin/env python3
"""Attach the verified proof closures of one commit to a new GitHub release.

    publish_release.py --tag v1.2.3 --commit SHA --repo OWNER/NAME --assets DIR [--dry-run]

DIR is the output directory of `export_proofs.py`. Nothing is uploaded unless every closure in it
matches its checksum and passed the gates. A release that already has assets is never changed, and
a tag that already exists must point to the commit from which the closures were built. The version
and the counts in the notes come from the exported manifest.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys
from typing import Any

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))

import export_proofs as ep  # noqa: E402

TAG = re.compile(r"v\d+\.\d+\.\d+(-[0-9A-Za-z.]+)?")


def check_assets(assets: pathlib.Path) -> dict[str, Any]:
    """Return the manifest of the closures in `assets`; raise unless all of them are verified."""
    keys = [spec["key"] for spec in ep.SYSTEM_PROOFS]
    ep.verify_export_dir(assets, keys)
    checked = {f"{key}.ndjson.gz" for key in keys} | {"SHA256SUMS.txt", "wasm-gate-report.json", "proofs.json", "system-proofs.json"}
    if other := sorted(path.name for path in assets.iterdir() if path.name not in checked):
        raise RuntimeError(f"{assets} has files that the export of this version does not make: {other}")
    manifest = json.loads((assets / "system-proofs.json").read_text(encoding="utf-8"))
    exported = [entry["key"] for entry in manifest["proofs"]]
    if exported != keys or manifest["proof_count"] != len(keys):
        raise RuntimeError(f"system-proofs.json lists {len(exported)} closures, expected exactly the {len(keys)} of SYSTEM_PROOFS")
    toolchain = (ep.REPO_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().rpartition(":")[2]
    if f"(Lean {toolchain})" not in manifest["exporter"]:
        raise RuntimeError(f"The closures were exported with {manifest['exporter']}, but lean-toolchain says {toolchain}")
    return manifest


def release_notes(manifest: dict[str, Any], commit: str) -> str:
    axiom_free = sum(1 for entry in manifest["proofs"] if entry.get("zero_axioms"))
    return (
        f"{manifest['proof_count']} proof closures of commit {commit}, exported with {manifest['exporter']} "
        f"and checked by {manifest['engine']}.\n\n"
        f"{axiom_free} closures use no axioms. The others use at most `propext`, `Classical.choice` and `Quot.sound`.\n\n"
        "`SHA256SUMS.txt` has the checksums, `wasm-gate-report.json` the size, memory and time of each check.\n"
    )


def gh(*args: str, absent: str) -> str | None:
    """Run `gh`; returns None if it fails with a message that matches `absent`."""
    res = subprocess.run(["gh", *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if res.returncode == 0:
        return res.stdout
    if re.search(absent, res.stderr):
        return None
    raise RuntimeError(f"`gh {' '.join(args)}` failed: {res.stderr.strip()}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--tag", required=True)
    ap.add_argument("--commit", required=True, help="Full SHA of the commit from which the closures were built")
    ap.add_argument("--repo", required=True, help="OWNER/NAME")
    ap.add_argument("--assets", type=pathlib.Path, required=True)
    ap.add_argument("--dry-run", action="store_true", help="Check everything and print the notes, but change nothing")
    args = ap.parse_args(argv)
    if not TAG.fullmatch(args.tag):
        raise RuntimeError(f"{args.tag!r} is not a release tag such as v1.2.3")

    manifest = check_assets(args.assets)
    notes = release_notes(manifest, args.commit)

    tagged = gh("api", f"repos/{args.repo}/commits/tags/{args.tag}", "--jq", ".sha", absent=r"HTTP (404|422)")
    if tagged is not None and tagged.strip() != args.commit:
        raise RuntimeError(f"Tag {args.tag} points to {tagged.strip()}, but the closures are from {args.commit}")
    release = gh("release", "view", args.tag, "--repo", args.repo, "--json", "assets", absent="release not found")
    if release is not None and json.loads(release)["assets"]:
        raise RuntimeError(f"Release {args.tag} already has assets; published proofs are not replaced, use a new tag")

    print(notes)
    if args.dry_run:
        return 0
    files = sorted(str(path) for path in args.assets.iterdir() if path.is_file())
    if release is not None:
        command = ["release", "upload", args.tag, *files, "--repo", args.repo]
    else:
        title = f"PhysProof System {args.tag}: verified proof closures"
        command = ["release", "create", args.tag, *files, "--repo", args.repo]
        command += ["--target", args.commit, "--title", title, "--notes", notes]
    return subprocess.run(["gh", *command]).returncode


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except RuntimeError as exc:
        raise SystemExit(f"ERROR: {exc}") from exc
