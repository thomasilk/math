#!/usr/bin/env bash
# The false rule claims the family can realize every length.
# First run ./check.sh build and ./check.sh export in this directory.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export RUST_MIN_STACK=134217728
: "$NANODA"
digest=a6d6f9153eb6cb49394abf6ab4e5ee93561b91bf428fd72b7c48c3b066b794fa
if [ "$(zstd -dcq work/proofs.ndjson.zst | sha256sum | cut -d ' ' -f1)" != "$digest" ]; then
  echo 'This test needs the exact export recorded in checks/export.sha256.' >&2
  exit 2
fi
{
  sed -n '/^import /p' Questions.lean
  sed -n '/^import MathLab[.]/p' Proof.lean
  sed '/^import /d; /^def Replacement /,/^def Shorter /s/M.card - L.card/M.card - M.card/' Questions.lean
  sed '/^import /d; /^#print axioms/d' Proof.lean
} >work/Negative.lean
if lake env lean -j1 work/Negative.lean >work/negative-lean.txt 2>&1; then
  echo 'Lean accepted an incorrect condition.' >&2
  exit 1
else
  echo "Lean exit code $?" >>work/negative-lean.txt
fi
# With the target changed, the elaborator infers M for the old list.
# Its next argument certifies that zero is absent from L.
grep -F 'error: Application type mismatch' work/negative-lean.txt
grep -F '0 ∉ L' work/negative-lean.txt
grep -F '0 ∉ M' work/negative-lean.txt
grep -F 'replace_list h hl' work/negative-lean.txt
# Expression 6004808 is the required number of additional levels in
# Questions.Replacement. Change the second argument from L.card
# (6004807) to M.card (6004805), leaving the proof terms unchanged.
if zstd -dcq work/proofs.ndjson.zst |
  sed 's/^{"app":{"arg":6004807,"fn":6004806},"ie":6004808}$/{"app":{"arg":6004805,"fn":6004806},"ie":6004808}/' |
  "$NANODA" nanoda.json >work/negative-export.txt 2>&1; then
  echo 'Nanoda accepted an incorrect condition.' >&2
  exit 1
else
  echo "Nanoda exit code $?" >>work/negative-export.txt
fi
grep -F 'self.def_eq' work/negative-export.txt
echo 'Both checkers rejected the substitution.'
