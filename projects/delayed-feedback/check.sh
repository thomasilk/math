#!/usr/bin/env bash
# The default mode checks the 15 exported results.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export RUST_MIN_STACK="${RUST_MIN_STACK:-134217728}"
case "${1:-kernel}" in
  build)
    lake build +Proof ;;
  replay)
    lake env leanchecker -v MathLab Proof Questions ;;
  export)
    : "${LEAN4EXPORT:?Set LEAN4EXPORT to the full executable path}"
    mapfile -t targets < targets.txt
    test "${#targets[@]}" -eq 15
    mkdir -p work
    lake env "$LEAN4EXPORT" Proof -- "${targets[@]}" |
      zstd -q -T1 -5 -f -o work/proofs.ndjson.zst -
    zstd -qdc work/proofs.ndjson.zst | sha256sum ;;
  kernel)
    : "${NANODA:?Set NANODA to the full executable path}"
    zstd -qdc work/proofs.ndjson.zst | "$NANODA" nanoda.json ;;
  *) echo "Use build, replay, export or kernel" >&2; exit 2 ;;
esac
