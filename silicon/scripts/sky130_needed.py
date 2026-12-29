#!/usr/bin/env python3
"""Decides whether CI has to harden the design for SKY130 again, and keeps the published sign-off if not.

`soc_loop.py --publish` replaces the whole /soc.json, and the SKY130 job adds its section `eda.sky130_librelane`
afterwards. When a push leaves the inputs of that job alone, the job is skipped. This script then saves the published
section to a file, and `soc_loop.py --sky130-from` puts it into the new manifest.

A push is compared with the commit that the published manifest names, not with the commit before the push: the run for
that one may have been cancelled in the queue. If anything about the published manifest is unclear, the job runs.
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import subprocess
import sys
import urllib.request
from typing import Any

REPO = pathlib.Path(__file__).resolve().parents[2]
USER_AGENT = "physproof-soc-loop/1.0"
INPUTS = (
    "silicon/rtl/",
    "silicon/eda/",
    "silicon/PhysProofSoC/RtlIr.lean",
    "integration/PhysProofSystem/EmitMain.lean",
    "silicon/scripts/extract_sky130_ppls.py",
    "silicon/scripts/sky130_netlist_lec.py",
)


def inputs_unchanged(base: str, repo: pathlib.Path = REPO) -> bool:
    """Whether the inputs of the SKY130 job are the same at `base` and at HEAD. False if `base` is unknown."""
    git = ["git", "-C", str(repo)]
    if subprocess.run([*git, "cat-file", "-e", f"{base}^{{commit}}"], stderr=subprocess.DEVNULL).returncode != 0:
        return False
    return subprocess.run([*git, "diff", "--quiet", base, "HEAD", "--", *INPUTS]).returncode == 0


def fetch_manifest(endpoint: str) -> Any:
    req = urllib.request.Request(f"{endpoint.rstrip('/')}/soc.json", headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            return json.loads(resp.read())
    except (OSError, ValueError) as exc:
        print(f"[sky130 warn] /soc.json: {exc}", file=sys.stderr)
        return None


def published_signoff(manifest: Any, repo: pathlib.Path = REPO) -> dict[str, Any] | None:
    """The published section, if it was made from the same inputs as HEAD has."""
    if not isinstance(manifest, dict) or not isinstance(manifest.get("eda"), dict):
        return None
    signoff, commit = manifest["eda"].get("sky130_librelane"), manifest.get("head_sha")
    if not isinstance(signoff, dict) or not isinstance(commit, str) or not re.fullmatch(r"[0-9a-f]{40}", commit):
        return None
    return signoff if inputs_unchanged(commit, repo) else None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--event", required=True, help="GitHub's event name")
    ap.add_argument("--endpoint", required=True)
    ap.add_argument("--keep", type=pathlib.Path, required=True, help="Where to save the published section if the job is not needed")
    args = ap.parse_args(argv)

    if args.event == "pull_request":  # publishes nothing, so there is nothing to keep
        needed = not inputs_unchanged("HEAD^1")
    elif args.event == "push":
        signoff = published_signoff(fetch_manifest(args.endpoint))
        needed = signoff is None
        if signoff is not None:
            args.keep.parent.mkdir(parents=True, exist_ok=True)
            args.keep.write_text(json.dumps(signoff, indent=2) + "\n", encoding="utf-8")
    else:
        needed = True
    print(f"[sky130] {'the job runs' if needed else 'inputs unchanged, the job is skipped'}", file=sys.stderr)
    print(f"run_sky130={'true' if needed else 'false'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
