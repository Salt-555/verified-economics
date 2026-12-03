#!/usr/bin/env bash
# Run every Lean verification gate. Any failure exits non-zero.
#
# HISTORY, and the reason this file has a self-test. Until 2026-12-02 the sorryAx
# check in this script was a NO-OP: `lake env lean` accepts exactly ONE file, so
# `lake env lean Econ/*.lean` printed its usage text and exited 1, and the usage
# text contains no "sorryAx" — so the grep could never fire, on any input, forever.
# An independent review found it. Since `sorry` is only a WARNING in Lean and
# `lake build` passes with warnings, that grep was the one machine check meant to
# catch a fake proof, and it was dead.
#
# Lesson encoded below: a detector that has never been shown to FIRE is not a
# detector. The self-test plants a known-bad file and fails the gate if the
# detector stays quiet.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0

echo "== build =="
lake build || fail=1

echo "== source scan: placeholders and new axioms (expect none) =="
if grep -rnE '(^|[[:space:]])(sorry|admit)([[:space:]]|$)|^axiom ' --include='*.lean' Econ/ Verified/; then
  echo "FAIL: placeholder or user axiom in a corpus source file"
  fail=1
fi

echo "== gate self-test: the sorry detector MUST fire =="
# drafts/Gap.lean declares `fake (x : ℝ) : x^2 + 1 > 0 := by sorry` on purpose.
# If the kernel does not report sorryAx for it, every green run below is theatre.
selftest=$(lake env lean drafts/Gap.lean 2>&1)
printf '%s\n' "$selftest" | grep -E 'depends on axioms' || true
if printf '%s\n' "$selftest" | grep -q 'sorryAx'; then
  echo "self-test OK: kernel reported sorryAx for the planted file"
else
  echo "FAIL: sorry detector did NOT fire on drafts/Gap.lean - this gate is dead"
  fail=1
fi

echo "== axiom ledger + error scan + sorryAx scan, per file =="
for f in Econ/*.lean Verified/*.lean; do
  echo "-- $f"
  out=$(lake env lean "$f" 2>&1)
  printf '%s\n' "$out" | grep -E 'depends on axioms|error|warning' || true
  if printf '%s\n' "$out" | grep -q 'sorryAx'; then
    echo "FAIL: sorryAx in the axiom ledger for $f"
    fail=1
  fi
  # Lean renders diagnostics as "<file>:<line>:<col>: error:". Match that shape,
  # not the bare word: the compiler's own usage banner mentions "errors".
  if printf '%s\n' "$out" | grep -qE ':[0-9]+:[0-9]+: error'; then
    echo "FAIL: Lean reported an error in $f"
    fail=1
  fi
done

echo "== done =="
if [ "$fail" -eq 0 ]; then echo "ALL GATES PASS"; else echo "GATES FAILED"; fi
exit "$fail"
