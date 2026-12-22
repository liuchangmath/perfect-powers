#!/bin/sh
# Regenerate all new certificates in a temporary directory and compare them.
set -eu
cd "$(dirname "$0")"
dest="$(mktemp -d)"
trap 'rm -rf "$dest"' EXIT
run_table() {
  script=$1
  section=$2
  family=$3
  python3 "${script}_certificates.py" "CyclotomicForms/Section$section/${family}Residues.lean" "$dest/${family}Blocks.lean"
  cmp "$dest/${family}Blocks.lean" "CyclotomicForms/Section$section/${family}Blocks.lean"
  echo "MATCH ${family}Blocks.lean"
}
run_table seven 11 Seven
run_table fourth 8 Fourth
run_table ninth 6 Ninth
python3 fifth_certificates.py "$dest/fifth"
count=0
for f in "$dest"/fifth/*.lean; do
  cmp "$f" "CyclotomicForms/Section10/$(basename "$f")"
  count=$((count+1))
done
test "$count" = 56
echo "MATCH fifth $count files"
python3 cube_certificates.py "$dest/cube"
count=0
for f in "$dest"/cube/*.lean; do
  cmp "$f" "CyclotomicForms/Section8/$(basename "$f")"
  count=$((count+1))
done
test "$count" = 37
echo "MATCH cube $count files"
python3 fifth_crosscheck.py
python3 fourth_crosscheck.py
