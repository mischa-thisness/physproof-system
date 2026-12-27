#!/usr/bin/env bash
# Hermetic network-isolated Lean/Lake CI wrapper (CNL-20261220-3702 G0-P0).
# Mitigates Lean 4 InitAttr.lean:241 / elaborator ambient network exfiltration by
# running `lake` inside `bwrap --unshare-net` on Linux CI runners once toolchain
# and cached artifacts are staged.
set -euo pipefail

if [ "$#" -lt 1 ]; then
  echo "Usage: run_bwrap_lake.sh <cmd> [args...]" >&2
  exit 2
fi

if command -v bwrap >/dev/null 2>&1 && bwrap --unshare-net --ro-bind / / -- true >/dev/null 2>&1; then
  WORKDIR="$(pwd)"
  BWRAP_ARGS=(
    --unshare-net
    --die-with-parent
    --ro-bind / /
    --dev /dev
    --proc /proc
    --bind /tmp /tmp
    --bind "$WORKDIR" "$WORKDIR"
  )
  if [ -d "${HOME}/.elan" ]; then
    BWRAP_ARGS+=(--bind "${HOME}/.elan" "${HOME}/.elan")
  fi
  REPO_PARENT="$(cd "${WORKDIR}/.." && pwd)"
  if [ -f "${REPO_PARENT}/lean-toolchain" ]; then
    BWRAP_ARGS+=(--bind "${REPO_PARENT}" "${REPO_PARENT}")
  fi
  exec bwrap "${BWRAP_ARGS[@]}" --chdir "$WORKDIR" -- "$@"
else
  echo "ERROR: bwrap --unshare-net does not work here, so the command was not run. Without this wrapper it has network access." >&2
  exit 1
fi
