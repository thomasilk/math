#!/usr/bin/env bash
# A false version would give a shared subspace at every length.
# First run ./check.sh build and ./check.sh export in this directory.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export RUST_MIN_STACK=134217728
: "$NANODA"
digest=1c9bd26143ca427cef62f381b30f75f2365da4b46bace3c9f343f70ec3166583
if [ "$(zstd -dcq work/proofs.ndjson.zst | sha256sum | cut -d ' ' -f1)" != "$digest" ]; then
  echo 'This test needs the exact export recorded in checks/export.sha256.' >&2
  exit 2
fi
{
  sed -n '/^import /p' Questions.lean
  sed -n '/^import MathLab[.]/p' Proof.lean
  sed '/^import /d; /^def WhichLengths /,/^def MomentRule /s/1 < r.gcd m/0 < r.gcd m/' Questions.lean
  sed '/^import /d; /^#print axioms/d' Proof.lean
} >work/Negative.lean
if lake env lean -j1 work/Negative.lean >work/negative-lean.txt 2>&1; then
  echo 'Lean accepted an incorrect condition.' >&2
  exit 1
else
  echo "Lean exit code $?" >>work/negative-lean.txt
fi
grep -F 'error: Type mismatch' work/negative-lean.txt
grep -F '1 < r.gcd' work/negative-lean.txt
grep -F '0 < r.gcd' work/negative-lean.txt
# Expression 5854035 is "1 < r.gcd m" in Questions.WhichLengths.
# Keep the gcd and all proof terms fixed. Apply "0 <" (5003)
# where the original applied "1 <" (67708).
if zstd -dcq work/proofs.ndjson.zst |
  sed 's/^{"app":{"arg":5854034,"fn":67708},"ie":5854035}$/{"app":{"arg":5854034,"fn":5003},"ie":5854035}/' |
  "$NANODA" nanoda.json >work/negative-export.txt 2>&1; then
  echo 'Nanoda accepted an incorrect condition.' >&2
  exit 1
else
  echo "Nanoda exit code $?" >>work/negative-export.txt
fi
grep -F 'self.def_eq' work/negative-export.txt
echo 'Both checkers rejected the substitution.'
