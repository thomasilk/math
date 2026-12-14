#!/usr/bin/env bash
# Usage in this directory:
#   bash check.sh [quick|original|build|replay|rebuild|negative]
# See README for tool versions and the trust boundary of each mode.
set -euo pipefail
cd "$(dirname "$0")"
mode=${1:-quick}
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1}
export RUST_MIN_STACK=134217728
export CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-"$PWD/work/target"}
mkdir -p work
BASE=${BASE:-"$PWD/work/discrepancy.ndjson.zst"}
URL=https://math.mit.edu/~drew/schanuel/exports/SchanuelDiscrepancies.solution.ndjson.zst
prefix_hash=20719a7cfe5f267dfc5856f0c91e33168684784f7f94d06031997bb006ee3b54
client_hash=2acbe578cb26b7e9761dadcb1c264a6cb6a00fbc5ab3728712a9e96d1f43fbc9
extension_hash=ce894e977c532d910e92ac100377a35cff4c6c796f243fadf87591b74ff992fd
check_hash() {
  local actual
  actual=$(zstd -dcq "$1" | sha256sum | cut -c1-64)
  printf '%s  %s (uncompressed)\n' "$actual" "$(basename "$1")"
  if [[ $actual != "$2" ]]; then
    printf 'Expected %s\n' "$2" >&2
    return 1
  fi
}
case "$mode" in
  replay)
    lake env leanchecker -v MathLab Questions Proof OutsideQuestions OutsideProof BlocksQuestions BlocksProof Clients
    echo "Replay completed."
    exit 0 ;;
  build|rebuild)
    lake build +Clients
    mapfile -t names < clients.txt
    test "${#names[@]}" -eq 37
    lake env "$LEAN4EXPORT" Clients -- "${names[@]}" |
      zstd -f -q -T1 -5 -o work/clients.ndjson.zst -
    check_hash work/clients.ndjson.zst "$client_hash"
    if [[ $mode == build ]]; then exit 0; fi ;;
  quick|original|negative) ;;
  *) echo 'Use quick, original, build, replay, rebuild or negative' >&2; exit 2 ;;
esac
if [[ ! -f "$BASE" ]]; then
  curl -fSL --retry 3 "$URL" -o "$BASE.part"
  check_hash "$BASE.part" "$prefix_hash"
  mv "$BASE.part" "$BASE"
else
  check_hash "$BASE" "$prefix_hash"
fi
if [[ $mode == original ]]; then
  zstd -dcq "$BASE" | "$NANODA" nanoda.json
  exit 0
fi
suffix=applications.ndjson.zst
if [[ $mode == rebuild ]]; then
  cargo build --manifest-path join/Cargo.toml --locked --release
  suffix=work/rebuilt.ndjson.zst
  zstd -dcq "$BASE" work/clients.ndjson.zst |
    "$CARGO_TARGET_DIR/release/apply_export" clients.txt |
    zstd -f -q -T1 -5 -o "$suffix" -
fi
check_hash "$suffix" "$extension_hash"
if [[ $mode == negative ]]; then
  # Leave both published and bundled files untouched. The temporary
  # last application has its conclusion replaced by a different one.
  zstd -dcq "$suffix" | python3 negative.py |
    zstd -f -q -T1 -5 -o work/wrong.ndjson.zst -
  suffix=work/wrong.ndjson.zst
  echo 'Negative control. Expect the independent checker to fail.' >&2
fi
zstd -dcq "$BASE" "$suffix" | "$NANODA" nanoda.json

