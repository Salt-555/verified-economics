#!/usr/bin/env bash
# Run every Lean verification gate. Any failure exits non-zero.
#
# HISTORY, kept because it is the load-bearing lesson of this repo. Green build !=
# checked proof: Lean treats `sorry` as a WARNING, so `lake build` reports
# "Build completed successfully" with a fake proof inside it.
#
#   v1  Greped `lake env lean Econ/*.lean` for sorryAx. `lean` accepts exactly ONE
#       file, so that command printed its usage banner and exited 1, and the banner
#       contains no "sorryAx" -- the grep could never fire, on any input, forever.
#       Dead from birth. Found by independent review, 2026-12-02.
#   v2  Added a per-file loop and a planted `by sorry` self-test. Still passed a
#       corpus file containing `exact (sorry : 1 = 1)` -- the kernel's warning
#       "declaration uses `sorry`" appeared in the gate's OWN output, unread, because
#       v2 grepped only sorryAx -- and an indented `axiom badAxiom : False` inside a
#       namespace, because the source regex anchored `^axiom ` and the theorem using
#       it had no `#print axioms` line. Reproduced end to end the same day. Same
#       failure as v1, one level up: a detector tested only on the shape it was
#       written for.
#
# v3 rules. Every one is exercised by a planted failure run through audit_file(),
# the same function that audits the corpus, so a passing probe means the real
# detector fired rather than a copy of it. A planted KNOWN-GOOD file must also be
# accepted, or the detectors are just always-red theatre of the opposite kind.
#   R0 the kernel reports no error in the file
#   R1 no declaration in the file may use `sorry`, in any spelling (kernel warning;
#      authoritative, and it needs no enumeration of declarations to work)
#   R2 no audited declaration may depend on sorryAx
#   R3 every audited declaration's axiom set must be a SUBSET of the allowed set, so
#      a new user axiom cannot enter through a proof. Not equality: depending on fewer
#      axioms than allowed is the good case, and v3 rejected it (see below).
#   R4 every theorem/lemma in a file must be audited (declaration count vs
#      '#print axioms' count), so a declaration cannot silently skip the audit
#   R5 no `axiom` declaration anywhere in a file, whitespace-tolerant (needed because
#      an UNUSED axiom is invisible to R3 -- nothing depends on it)
# R1 covers private declarations too, since the kernel warns per declaration rather
# than per audit line; that is why there is no separate private-declaration rule.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0
FILES=$(ls Econ/*.lean Verified/*.lean 2>/dev/null)
LEDGER=/tmp/lean_axiom_audit.txt
: > "$LEDGER"

# The three Lean builtins mathlib allows. Anything else -- sorryAx, a user axiom,
# an axiom introduced from inside a namespace -- fails R3.
allowed_axioms='[propext, Classical.choice, Quot.sound]'
allowed_names=' propext Classical.choice Quot.sound '

# Declaration recognizer for R4. LIMITS, stated because this rule is a text heuristic
# and a heuristic you do not know the limits of is a false-positive generator: it
# misses declarations whose name is preceded by `private`/`noncomputable`, or wrapped
# in `theorem {a, b} :` (mutual), or inside a `where` clause. Each of those would show
# up as audits > decls, i.e. gate red, which is the safe direction (loud, not silent).
# The dangerous direction -- decls > audits because prose looked like a theorem -- is
# why the pattern requires a binder, a colon, or end-of-line after the name.
# The follow-set must include `[`: a theorem whose first binder is a typeclass
# binder (`theorem foo [Fintype K] ...`) was invisible to this count, which is
# exactly how three new theorems in Econ/Prices.lean nearly slipped past R4 on
# 2026-12-03. Bracket classes are split into `[[(]` and `[{:}]` so that `[` and
# `:` never sit adjacent inside one class (`[:` is a collating/class introducer
# and has already produced one invalid-ERE gate bug in this repo).
# The name class must include `'`: on 2026-12-03 `one_unit_law_of_demand'_exists`
# in Econ/Demand.lean was invisible to this recognizer, which counted 6
# declarations against 7 audit lines. Lean permits primes in identifiers, so a
# prime-bearing name is a legal theorem that this rule would silently stop
# counting. That is the silent direction, so the class was widened rather than the
# theorem renamed to suit the tool.
# The identifier class is deliberately NEGATED ("anything that is not a space, a
# bracket, a brace, a colon or a $") rather than `[A-Za-z0-9_']+`. On 2026-12-04 CI
# went red with "10 declarations but 11 '#print axioms' lines" on
# Econ/Calculation.lean while every local run was green: the runner's locale is
# C/POSIX, and under LC_ALL=C the ASCII class refuses to match the name
# `pq_feasibility_differs_at_S₀`, so one theorem silently left both R4 and R6. A
# count that depends on the locale of the machine reading it is not a count. The
# negated class is byte-wise identical in C and UTF-8; the second counter-control
# below (gap_ok_₁) is the standing proof of that.
DECL_RE="^(public +)?(theorem|lemma) +[^ ():{[$]+ *([[(]|[{:}]|\$)"

# audit_file FILE: compile FILE with the kernel, apply R0-R3, append its output to
# the ledger. Returns 0 iff the file passes every rule.
audit_file() {
  local f="$1" out got local_fail=0
  out=$(lake env lean "$f" 2>&1)
  # Lean renders diagnostics as "<file>:<line>:<col>: error:". Match that shape, not
  # the bare word: the compiler's usage banner mentions "errors" (see v1).
  if grep -qE ':[0-9]+:[0-9]+: error' <<<"$out"; then
    echo "  FAIL R0 ($f): the kernel reported an error"; local_fail=1
  fi
  # R1: backticks in the message vary, so match the sentence around `sorry`.
  if grep -q "declaration uses .sorry" <<<"$out"; then
    echo "  FAIL R1 ($f): a declaration in $f uses sorry"; local_fail=1
  fi
  if grep -q "sorryAx" <<<"$out"; then
    echo "  FAIL R2 ($f): a declaration in $f depends on sorryAx"; local_fail=1
  fi
  # R3 as a SUBSET test, not an equality test. v3 compared the printed set with
  # `allowed_axioms` verbatim, which rejected `Medium.trades_symmetric` for depending
  # on NO axioms and `Medium.barter_is_not_a_medium` for not needing Choice — the
  # constructive results in the corpus were the ones going red (2026-12-03). What has
  # to be forbidden is any axiom OUTSIDE the allowed three, and that is what still
  # fires on sorryAx and on a planted user axiom in the self-test.
  while IFS= read -r line; do
    got=${line##*depends on axioms: }
    inner=${got#\[}; inner=${inner%\]}
    if [ -n "$inner" ]; then
      IFS=',' read -ra ax_arr <<< "$inner"
      for ax in "${ax_arr[@]}"; do
        ax=${ax##[[:space:]]}; ax=${ax%%[[:space:]]}
        case "$allowed_names" in
          *" $ax "*) ;;
          *) echo "  FAIL R3 ($f): axiom outside the allowed set: $ax  (in $got)"
             local_fail=1 ;;
        esac
      done
    fi
  done < <(grep "depends on axioms:" <<<"$out")
  # R4, applied to whatever file is being audited, probe or corpus. A declaration is
  # a line whose `theorem`/`lemma` keyword is followed by an identifier and then a
  # binder, a colon, or end of line. Prose at column 0 inside a docstring ("theorem
  # is a restatement with the hypotheses...") is not a declaration, and matching it
  # anyway turned this rule into a false-positive machine on the repo's own files --
  # which is how gates get ignored. It is still a text heuristic; see DECL_RE.
  local decls audits rc_d rc_a
  decls=$(grep -cE "$DECL_RE" "$f"); rc_d=$?
  audits=$(grep -c '^#print axioms ' "$f"); rc_a=$?
  if [ "$rc_d" -gt 1 ] || [ "$rc_a" -gt 1 ]; then
    # grep exit >1 means the SCAN broke (bad pattern, unreadable file), not "no
    # matches". v1 of this gate turned a tool error into "no finding"; the naive
    # `|| true` version of this line turned a tool error into a FINDING. Both
    # directions have to be loud, so a broken scan is its own failure.
    echo "  FAIL R4 ($f): declaration scan itself broke (grep rc=$rc_d/$rc_a)"; local_fail=1
  elif [ "$decls" != "$audits" ]; then
    echo "  FAIL R4 ($f): $decls declarations but $audits '#print axioms' lines"; local_fail=1
  fi
  # R5: no axiom declarations. Function-scoped so the probes test it too.
  if grep -qE '^[[:space:]]*axiom\b' "$f"; then
    echo "  FAIL R5 ($f): declares an axiom"; local_fail=1
  fi
  printf '%s\n' "$out" >> "$LEDGER"
  return $local_fail
}

echo "== build =="
lake build || fail=1

echo "== R5 source scan: no axiom declarations in the corpus =="
if grep -rnE '^[[:space:]]*axiom\b' --include='*.lean' $FILES; then
  echo "FAIL R5: a corpus file declares an axiom"
  fail=1
fi

echo "== self-test: each detector must fire on its planted failure =="
# Shapes taken from failures that actually got through, not imagined ones.
probes=(
  # (1) bare tactic-mode sorry, with an audit line present: R2 and R3 both see it.
  'import Mathlib
public section
theorem gap_bare : (1 : ℕ) = 2 := by sorry
#print axioms gap_bare'
  # (2) the v2 bypass -- term-mode sorry inside parentheses, no audit line, and an
  # honest audited sibling so the file looks normal. Only R1 can catch this.
  'import Mathlib
public section
theorem gap_paren : (1 : ℕ) = 1 := by exact (sorry : (1 : ℕ) = 1)
theorem gap_honest : (2 : ℕ) = 2 := by rfl
#print axioms gap_honest'
  # (3) the v2 bypass -- a user axiom declared inside a namespace and used by a
  # theorem. R5 sees the declaration text; R3 sees it through the proof.
  'import Mathlib
public section
namespace HiddenProbe
  axiom badAxiom : False
end HiddenProbe
theorem gap_uses_axiom : False := HiddenProbe.badAxiom
#print axioms gap_uses_axiom'
  # (4) an UNUSED axiom: no proof depends on it, so R3 is blind to it and only a
  # declaration scan can see it. This is the shape R5 exists for.
  'import Mathlib
public section
namespace UnusedProbe
  axiom sleeper : False
end UnusedProbe
theorem gap_clean : (1 : ℕ) = 1 := by rfl
#print axioms gap_clean'
  # (5) a declaration with no audit line at all: silent omission, the hole R4 closes.
  'import Mathlib
public section
theorem gap_audited : (1 : ℕ) = 1 := by rfl
theorem gap_unaudited : (2 : ℕ) = 2 := by rfl
#print axioms gap_audited'
  # (6) a file that does not even compile: R0 must not let a broken file look clean.
  'import Mathlib
public section
theorem gap_broken : (1 : ℕ) = 2 := by rfl
#print axioms gap_broken'
)
i=0
for probe in "${probes[@]}"; do
  i=$((i+1))
  printf '%s\n' "$probe" > "drafts/Gap${i}.lean"
  if audit_file "drafts/Gap${i}.lean"; then
    echo "FAIL: gate is BLIND to planted failure shape #$i -- this gate is dead"
    fail=1
  else
    echo "self-test OK: shape #$i rejected"
  fi
done
rm -f drafts/Gap[0-9].lean

# Counter-control: a genuinely clean file must pass, or the detectors are always-red.
# The second theorem carries a typeclass binder on purpose: if DECL_RE ever stops
# counting `theorem foo [Cls] ...`, audits outnumber decls here and the
# counter-control goes red instead of the gap going silent.
printf 'import Mathlib\npublic section\ntheorem gap_ok : (1 : ℕ) + 1 = 2 := by rfl\n#print axioms gap_ok\ntheorem gap_ok_inst [Nonempty ℕ] : (1 : ℕ) + 1 = 2 := by rfl\n#print axioms gap_ok_inst\n' > drafts/GapOk.lean
if audit_file "drafts/GapOk.lean"; then
  echo "counter-control OK: a clean file is accepted, so the detectors discriminate"
else
  echo "FAIL: detectors rejected a clean file -- they are not usable as a gate"
  fail=1
fi
rm -f drafts/GapOk.lean

# Second counter-control, added the day CI went red for a locale reason and the local
# run stayed green. A theorem whose name carries a subscript digit: if DECL_RE ever
# regresses to an ASCII identifier class, this file's audits outnumber its
# declarations and the gate says so HERE, instead of quietly undercounting the
# corpus headline by one on a C/POSIX runner.
printf 'import Mathlib\npublic section\ntheorem gap_ok_one₀ : (1 : ℕ) + 1 = 2 := by rfl\n#print axioms gap_ok_one₀\n' > drafts/GapUni.lean
if audit_file "drafts/GapUni.lean"; then
  echo "counter-control OK: a clean subscript-named theorem is counted, so DECL_RE is locale-safe"
else
  echo "FAIL: detectors rejected a clean subscript-named theorem -- DECL_RE is locale-sensitive"
  fail=1
fi
rm -f drafts/GapUni.lean

echo "== R0-R5 axiom ledger, per corpus file =="
for f in $FILES; do
  echo "-- $f"
  audit_file "$f" || fail=1
done

# R6: the README's headline theorem count is a CITATION whose source is the corpus,
# so it is checked rather than remembered. On 2026-12-03 I re-derived this number by
# hand twice and got two different answers, because `grep -c gap_` counts gate output
# lines as well as planted canaries. A number that costs two minutes to verify should
# not be typed. The README carries the value in an HTML comment (invisible when
# rendered) next to the prose that states it, so the prose can stay in words.
echo "== R6 README theorem count == "
README_COUNT=$(grep -oE '<!-- theorem-count: [0-9]+ -->' README.md 2>/dev/null | grep -oE '[0-9]+' | head -1)
ACTUAL_COUNT=0
for f in $FILES; do
  n=$(grep -Ec "$DECL_RE" "$f" 2>/dev/null || echo 0)
  ACTUAL_COUNT=$(( ACTUAL_COUNT + n ))
done
if [ -z "$README_COUNT" ]; then
  echo "  FAIL R6: README.md has no '<!-- theorem-count: N -->' marker, so its headline number is unverified"
  fail=1
elif [ "$README_COUNT" -ne "$ACTUAL_COUNT" ]; then
  echo "  FAIL R6: README claims $README_COUNT theorems, corpus declares $ACTUAL_COUNT"
  fail=1
else
  echo "  OK: README claims $README_COUNT, corpus declares $ACTUAL_COUNT"
fi

echo "== R7 citability: every module file with a namespace must have 'public section' =="
# A `module` file that opens a `namespace` but never says `public section` compiles
# fine and passes R0-R6 while exporting EVERY theorem under a `_private.*` name that no
# downstream file or paper can cite. Found on Shape/Pipeline/Aggregate on 2026-12-03; the
# gate was blind to it. Codified so a new file cannot silently repeat the defect.
for f in $FILES; do
  if grep -qE '^module$' "$f" && grep -qE '^namespace ' "$f" && ! grep -qE '^public section' "$f"; then
    echo "  FAIL R7 ($f): module file with a namespace and no 'public section' -> theorems exported as _private (uncitable)"
    fail=1
  fi
done

# ------------------------------------------------------------------------ rule P8
# The prose is a claim too, and until now no gate could see it. scripts/prose.py
# reconciles the README fold-outs and docs/*.md against the corpus: every lean block
# must be the file it names, where a quote is allowed to stop short ONLY if the file
# continues with `:=` there (that rule is what caught the README showing three of the
# four conjuncts of `ranking_flip_needs_no_shortfall`, dropping the half that says the
# ranking flips back); the headline theorem count must decompose into the README's own
# per-file numbers rather than matching a file glob by luck (152 == 152 while the
# table summed to 149); and no paragraph may claim a quotation verbatim beside a
# reconstructed formula without stating its scope.
echo "== P8 prose reconciles with the corpus =="
repo_here="$(cd "$(dirname "$0")/.." && pwd)"
if python3 "$repo_here/scripts/prose.py" --prose-root "$repo_here" --corpus-root "$repo_here"; then
  echo "  OK: README and docs say what the files say"
else
  echo "  FAIL P8: prose disagrees with the corpus (report above)"
  fail=1
fi

echo "== done =="
if [ "$fail" -eq 0 ]; then echo "ALL GATES PASS"; else echo "GATES FAILED"; fi
echo "ledger: $LEDGER (unique axiom sets below)"
grep "depends on axioms" "$LEDGER" | sed -E 's/.*depends on axioms: //' | sort -u
exit "$fail"
