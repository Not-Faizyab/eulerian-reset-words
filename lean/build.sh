#!/bin/sh
# Checks the formal proof. Needs only the Lean 4 compiler (tested with v4.24.0); no Mathlib.
# Usage: LEAN=/path/to/lean sh build.sh
# ResetA-F: the case of odd n.  FamA-I: the whole family, all n >= 4; final statements in FamI.lean.
# FamW: the explicit shortest reset word for odd n (Theorem 1).
set -e
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
for f in ResetA ResetB ResetC ResetD ResetE ResetF \
         FamA FamA2 FamA3 FamB FamC FamD FamE FamF FamS FamG FamH FamI FamW; do
  echo "checking $f"
  LEAN_PATH=. "$LEAN" -o "$f.olean" "$f.lean"
done
echo "all files accepted"
