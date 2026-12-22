#!/bin/sh
# Optional independent generation and corruption test for the two split primes.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
dest="$(mktemp -d)"
trap 'rm -rf "$dest"' EXIT
file=CyclotomicForms/Squares/GlobalSplit19.lean
lake env lean --run "$PWD/GenerateSplit19.lean" > "$dest/identities"
awk '/^private theorem product37 / {copy=1} copy {print} /^  exact h9$/ {n++} n==2 {exit}' "$file" > "$dest/original"
cmp "$dest/original" "$dest/identities"
echo 'MATCH 18 product reductions for 37 and 113'
{
    sed '/^private theorem product37 /,$d' "$file"
    cat "$dest/identities"
    printf '\nend\nend CyclotomicForms.SquareField\n'
} > "$dest/Verified.lean"
lake env lean "$dest/Verified.lean"
echo 'PASS generated identities'
sed 's/linear_combination (1)\*ht/linear_combination (2)*ht/' "$dest/Verified.lean" > "$dest/Corrupted.lean"
if cmp -s "$dest/Verified.lean" "$dest/Corrupted.lean"; then
    echo 'No changed witness' >&2
    exit 1
fi
if lake env lean "$dest/Corrupted.lean" > "$dest/rejection" 2>&1; then
    echo 'Unexpectedly accepted the corrupted witness' >&2
    exit 1
fi
grep -m 1 'ring failed' "$dest/rejection" || { cat "$dest/rejection"; exit 1; }
echo 'PASS Lean rejected the corrupted divisibility witness'
