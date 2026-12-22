#!/bin/sh
# Use --full to require an unconditional declaration of the article's main theorem.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
case "${1:-}" in
    ""|--full) ;;
    *) printf '%s\n' "Usage: sh verify.sh [--full]" >&2; exit 64 ;;
esac
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
if ! lake env lean "$PWD/Audit.lean" > "$log" 2>&1; then
    cat "$log" >&2
    exit 1
fi
cat "$log"
grep -q '^PASS: ' "$log"
lake env lean "$PWD/Examples.lean"
lake env leanchecker -v CyclotomicForms.Section12
if ! grep -q '^FULL_TARGET: FOUND' "$log"; then
    printf '%s\n' 'Partial formalization only. An unconditional ClassificationTheorem is still required.' >&2
    if [ "${1:-}" = --full ]; then exit 2; fi
fi
