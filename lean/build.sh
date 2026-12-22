#!/bin/sh
# Checks the formal proof. Needs only the Lean 4 compiler (tested with v4.24.0); no Mathlib.
# Usage: LEAN=/path/to/lean sh build.sh
set -e
cd "$(dirname "$0")"
LEAN="${LEAN:-lean}"
for f in ResetA ResetB ResetC ResetD ResetE ResetF; do
  echo "checking $f"
  LEAN_PATH=. "$LEAN" -DwarningAsError=false -o "$f.olean" "$f.lean"
done
echo "all files accepted"
