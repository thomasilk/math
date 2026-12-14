#!/usr/bin/env bash
# Diagnostic negative controls. First run "bash check.sh export".
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export RUST_MIN_STACK="${RUST_MIN_STACK:-134217728}"
: "${NANODA:?Set NANODA to the path to nanoda_bin}"
digest=ce5ba3521249c88f0d573a5e2888d5dc986e6fd468eac77faad52c6c6c2dc1d2
if [ "$(zstd -dcq work/proofs.ndjson.zst | sha256sum | cut -d ' ' -f1)" != "$digest" ]; then
  echo "This diagnostic needs the exact serialized export identified in the README." >&2
  exit 2
fi
# Isolate Sharp in a local test file and edit only the statement.
{
  sed '1a public import MathLab.InfoSharp
s/s.card = 1)/s.card = 2)/' Questions.lean
  printf '\nnamespace Proof\nopen MathLab.FiniteInfo\nopen scoped Classical\n\n'
  sed -n '/^theorem sharp /,/^end Proof/p' Proof.lean
} >work/Negative.lean
if lake env lean -j1 work/Negative.lean >work/negative-lean.txt 2>&1; then
  echo "Lean unexpectedly accepted the change" >&2
  exit 1
else
  echo "Lean exit code $?" >>work/negative-lean.txt
fi
grep -F 's.card = 2' work/negative-lean.txt
grep -F 's.card = 1' work/negative-lean.txt
# In the exported statement, change exactly the argument that supplies 1 to 2.
# The old proof still applies the lemma with conclusion s.card = 1.
if zstd -dcq work/proofs.ndjson.zst |
  sed 's/^{"app":{"arg":1766,"fn":1497263},"ie":1497264}$/{"app":{"arg":32760,"fn":1497263},"ie":1497264}/' |
  "$NANODA" nanoda.json >work/negative-export.txt 2>&1; then
  echo "Nanoda unexpectedly accepted the change" >&2
  exit 1
else
  echo "nanoda exit code $?" >>work/negative-export.txt
fi
grep -F 'self.def_eq' work/negative-export.txt
echo 'Both checkers rejected the changed statement.'

