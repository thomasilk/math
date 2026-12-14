#!/usr/bin/env bash
# Inject the single-budget constant into the double-budget question.
# The supporting proof stays unchanged. First run check.sh build and export.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export RUST_MIN_STACK="${RUST_MIN_STACK:-134217728}"
: "${NANODA:?Set NANODA to the path to nanoda_bin}"
digest=9c2354b674cc7bb9acea2f8c2fff6fbfb47774939bd6d0a2cbd452eb452729f5
if [ "$(zstd -dcq work/proofs.ndjson.zst | sha256sum | cut -d ' ' -f1)" != "$digest" ]; then
  echo 'This test needs the exact serialized export recorded in checks/export.sha256.' >&2
  exit 2
fi
{
  sed -n '/^import /p' Questions.lean
  sed -n '/^import MathLab[.]/p' Proof.lean
  sed '/^import /d; /^def DoubleLimit :/,/^def SingleLimitSharp :/s/77\/4/75\/4/' Questions.lean
  sed '/^import /d; /^#print axioms/d' Proof.lean
} >work/Negative.lean
if lake env lean -j1 work/Negative.lean >work/negative-lean.txt 2>&1; then
  echo 'Lean accepted an incorrect limit.' >&2
  exit 1
else
  echo "Lean exit code $?" >>work/negative-lean.txt
fi
grep -F 'error: Type mismatch' work/negative-lean.txt
grep -F 'nhds (77 / 4)' work/negative-lean.txt
grep -F 'Questions.DoubleLimit' work/negative-lean.txt
# Expression 3884970 is the body of Questions.DoubleLimit.
# Its last argument nhds (77/4) is expression 3884969. Substitute
# expression 3880445, nhds (75/4) from Questions.SingleLimit.
if zstd -dcq work/proofs.ndjson.zst |
  sed 's/^{"app":{"arg":3884969,"fn":3884967},"ie":3884970}$/{"app":{"arg":3880445,"fn":3884967},"ie":3884970}/' |
  "$NANODA" nanoda.json >work/negative-export.txt 2>&1; then
  echo 'Nanoda accepted an incorrect limit.' >&2
  exit 1
else
  echo "Nanoda exit code $?" >>work/negative-export.txt
fi
grep -F 'self.def_eq' work/negative-export.txt
echo 'Both checkers rejected the substitution.'
