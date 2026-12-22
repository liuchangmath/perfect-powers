#!/bin/sh
# Optional regeneration and negative test. No output of GP is used by lake build.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
dest="$(mktemp -d)"
trap 'rm -rf "$dest"' EXIT
case "$dest" in /*) ;; *) dest="$(pwd)/$dest";; esac
lake env lean --run "$PWD/GenerateFifteen.lean" > "$dest/FifteenData.lean"
cmp "$dest/FifteenData.lean" CyclotomicForms/Section6/FifteenData.lean
echo 'MATCH FifteenData.lean (four evaluation points and 26 identities)'
lake env lean "$dest/FifteenData.lean"
echo 'PASS generated identities'
# Add 1 to the proposed divisibility witness in row 001. Leave the goal unchanged.
sed '/^private theorem row001 /,/^  linear_combination /s/,?_⟩$/+1,?_⟩/' \
  "$dest/FifteenData.lean" > "$dest/Corrupted.lean"
if cmp -s "$dest/FifteenData.lean" "$dest/Corrupted.lean"; then
    echo 'Negative test did not modify the witness' >&2
    exit 1
fi
if lake env lean "$dest/Corrupted.lean" > "$dest/rejection" 2>&1; then
    echo 'Unexpectedly accepted a corrupted witness' >&2
    exit 1
fi
grep -m 1 'ring failed' "$dest/rejection" || { cat "$dest/rejection"; exit 1; }
echo 'PASS Lean rejected the corrupted witness for row 001'
