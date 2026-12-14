#!/usr/bin/env bash
# Diagnostic negative controls. First run "bash check.sh export".
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export RUST_MIN_STACK="${RUST_MIN_STACK:-134217728}"
: "${NANODA:?Set NANODA to the path to nanoda_bin}"
digest=d9726e86b141b9b92a688923dfdef975b2d04cb44274606f8a378602b327cfbe
if [ "$(zstd -dcq work/proofs.ndjson.zst | sha256sum | cut -d ' ' -f1)" != "$digest" ]; then
  echo "This diagnostic needs the exact serialized export identified in the README." >&2
  exit 2
fi
# Change only the value in the question, leaving the proof intact.
{
  sed '/^public import Questions/d; /^@\[expose\]/,$d' Proof.lean
  sed '1d; s/bill S W 0 P = 2/bill S W 0 P = 1/' Questions.lean
  sed -n '/^namespace Proof/,/^end Proof/p' Proof.lean
} >work/Negative.lean
if lake env lean -j1 work/Negative.lean >work/negative-lean.txt 2>&1; then
  echo "Lean unexpectedly accepted the change" >&2
  exit 1
else
  echo "Lean exit code $?" >>work/negative-lean.txt
fi
grep -F '⊢ 2 = ↑1' work/negative-lean.txt
# In the serialized proposition, change the right side of the first bill
# equation from two (expression 980) to one (936). Leave the proof alone.
if zstd -dcq work/proofs.ndjson.zst |
  sed 's/^{"app":{"arg":980,"fn":1717007},"ie":1717008}$/{"app":{"arg":936,"fn":1717007},"ie":1717008}/' |
  "$NANODA" nanoda.json >work/negative-export.txt 2>&1; then
  echo "Nanoda unexpectedly accepted the change" >&2
  exit 1
else
  echo "nanoda exit code $?" >>work/negative-export.txt
fi
grep -F 'self.def_eq' work/negative-export.txt
echo 'Both checkers rejected the changed statement.'


