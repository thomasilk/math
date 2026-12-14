#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export RUST_MIN_STACK="${RUST_MIN_STACK:-134217728}"
case "${1:-lean}" in
  lean) lake --no-ansi build +Proof
        lake env leanchecker -v MathLab Questions Proof ;;
  export) : "${LEAN4EXPORT:?Set LEAN4EXPORT to the path of lean4export}"
          : "${NANODA:?Set NANODA to the path of nanoda_bin}"
          lake --no-ansi build +Proof
          mkdir -p work
          mapfile -t targets <targets.txt
          lake env "$LEAN4EXPORT" Proof -- "${targets[@]}" | zstd -q -T1 -c > work/proofs.ndjson.zst
          zstd -dcq work/proofs.ndjson.zst | sha256sum
          zstd -dcq work/proofs.ndjson.zst | "$NANODA" nanoda.json ;;
  examples) python3 experiment/check.py ;;
  *) echo "Usage: bash check.sh lean|export|examples" >&2; exit 2 ;;
esac

