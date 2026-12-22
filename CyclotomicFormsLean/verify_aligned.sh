#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
sh verify.sh --full
lake env leanchecker -v CyclotomicForms.Squares
lake env leanchecker -v CyclotomicForms.Aligned
lake env lean "$PWD/CheckPaper.lean"
printf '%s\n' 'PASS: aligned edition'
