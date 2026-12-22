#!/bin/sh
# Optional regeneration and negative test. No output of GP is used by lake build.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
dest="$(mktemp -d)"
trap 'rm -rf "$dest"' EXIT
case "$dest" in /*) ;; *) dest="$(pwd)/$dest";; esac
lake env lean --run "$PWD/GenerateTwentyOne.lean" > "$dest/TwentyOneData.lean"
cmp "$dest/TwentyOneData.lean" CyclotomicForms/Section6/TwentyOneData.lean
echo 'MATCH TwentyOneData.lean (six evaluation points and 80 identities)'
lake env lean "$dest/TwentyOneData.lean"
echo 'PASS generated identities'
# Add 1 to the proposed divisibility witness in row 0001. Leave the goal unchanged.
sed '/^private theorem row0001 /,/^  linear_combination /s/,?_⟩$/+1,?_⟩/' \
  "$dest/TwentyOneData.lean" > "$dest/Corrupted.lean"
if cmp -s "$dest/TwentyOneData.lean" "$dest/Corrupted.lean"; then
    echo 'Negative test did not modify the witness' >&2
    exit 1
fi
if lake env lean "$dest/Corrupted.lean" > "$dest/rejection" 2>&1; then
    echo 'Unexpectedly accepted a corrupted witness' >&2
    exit 1
fi
grep -m 1 'ring failed' "$dest/rejection" || { cat "$dest/rejection"; exit 1; }
echo 'PASS Lean rejected the corrupted witness for row 0001'
