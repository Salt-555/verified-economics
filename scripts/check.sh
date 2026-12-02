#!/usr/bin/env bash
# Run every Lean verification gate for Econ/. Any failure exits non-zero.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0

echo "== build =="
lake build || fail=1

echo "== forbidden declarations (expect none) =="
if grep -rn 'sorry\|admit\|^axiom ' Econ/; then fail=1; fi

echo "== axiom ledger =="
for f in Econ/*.lean; do
  echo "-- $f"
  lake env lean "$f" 2>&1 | grep -E 'depends on axioms|error|warning'
done
if lake env lean Econ/*.lean 2>&1 | grep -q sorryAx; then
  echo "FAIL: sorryAx appears in the axiom ledger"
  fail=1
fi

echo "== done =="
if [ "$fail" -eq 0 ]; then echo "ALL GATES PASS"; else echo "GATES FAILED"; fi
exit "$fail"
