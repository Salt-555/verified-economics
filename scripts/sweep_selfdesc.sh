#!/usr/bin/env bash
# Release-time sweep for stale / unscoped self-description claims. NOT A GATE.
#
# Why this exists. Two defects shipped in this repo's prose that no mechanical gate
# could see, because both are semantic: a blanket claim the corpus contradicts.
#   - README: "Nothing about the Austrian program is claimed in this repository yet"
#     -- stale; it outlived eight proved Austrian results (defect D1, fixed 2026-12-09).
#   - docs/ledger.md header: "Every declaration below reports the same axiom set"
#     -- contradicted by the file's own table and by the gate's printed axiom sets
#     (defect D2, fixed 2026-12-09).
# Both are the same class: an absolute self-description sentence ("nothing ... is
# claimed", "every declaration ... the same", "all N results rest on ...") whose scope
# or truth the table, the files, or the gate disagree with.
#
# Why this is a human sweep and not a hard rule. A prose.py rule (P4) for this class
# was attempted and rejected on evidence, not taste. Run against the current tree a
# natural narrow rule -- flag blanket claims with no file/list/section scope -- fires
# on three TRUE statements: a scoped "nothing here is claimed to have been proved
# unless it has a row in the ledger" (docs/austrian-map.md), a citations.md table
# line, and the per-section "same axiom set for all fourteen/three/four" rows in
# docs/ledger.md (each scoped to the file its section documents). Every one is
# language the repo deliberately keeps. Clearing them needs per-case exemptions that
# would rot the moment someone writes a new true sentence, and a gate that flags true
# statements gets ignored -- which is how real gates die. So the recurrence guard
# splits:
#   - the STRUCTURAL part stays mechanical: P1/P1b/P1c/P2/P3 and R3/R6 keep checking
#     fold-out fidelity, ledger names, counted-theorem coverage, headline counts,
#     verbatim-beside-a-warning, axiom subsets and the theorem count;
#   - the SEMANTIC part is this sweep plus the read-only reviewer waves, where a human
#     judges scope and truth against the corpus.
#
# Usage:  bash scripts/sweep_selfdesc.sh
# Exit is always 0: this prints hits for a person to adjudicate, it never fails a build.
#
# Triage. Each hit is marked [UNSCOPED] or [scoped] by whether the line itself names a
# file, section, list, or a per-file count. [UNSCOPED] hits are the defect candidates:
# review those first. [scoped] hits still need a truth check, but they already say what
# they range over. The marker is a hint, not a verdict -- a claim scoped by surrounding
# section context (not the line itself) still shows as [UNSCOPED]; read the context.
#
# Adjudication (the Task 1.3 criteria). A hit is a DEFECT only if it is BOTH
#   (a) unscoped -- it does not name the file / section / list it ranges over, and
#   (b) contradicted -- the corpus, the ledger table, or `bash scripts/check.sh` says
#       otherwise.
# A hit that is scoped-and-true stays; it is doing the repo's job of saying exactly
# what it will and will not claim. Retraction and withdrawal rows are legitimate by
# design: this repo keeps its mistakes visible on purpose.

repo="$(cd "$(dirname "$0")/.." && pwd)"
cd "$repo" || exit 1

# The blanket-claim class that has actually bitten: whole-repo/whole-corpus negation,
# axiom-uniformity, "all N results/declarations" summaries, and stale "not yet
# claimed/proved" status. Deliberately excludes bare "nothing about/here says" (scoping
# statements, not status claims) and "never" (ordinary prose).
PATTERN='nothing[^.]*\b(claimed|proved|proven)\b|no result\b|every declaration\b|all [0-9]+ (results|declarations)\b|\bnot yet (claimed|proved|done|encoded)\b|same axiom set|all (rest|depend) on|reports the same'
# Structural fold-out boilerplate: a completeness statement, not a claim about results.
BOILER='Every declaration the file makes is listed below'
# In-line scoping cues: a named file, an explicit section/list scope, or a per-file count.
SCOPE_CUE='(Econ|Verified)/[A-Za-z0-9_]+\.lean|in this file|this file|the file|in that list|that list|this section|has a row|all [0-9]+ |[0-9]+ (results|declarations)'

unscoped=""
scoped=""
for f in README.md docs/*.md; do
  [ -f "$f" ] || continue
  while IFS= read -r line; do
    ln="${line%%:*}"
    txt="${line#*:}"
    txt="${txt#"${txt%%[![:space:]]*}"}"          # ltrim
    if printf '%s' "$txt" | grep -qF -- "$BOILER"; then
      continue
    fi
    entry="$(printf '%s:%s: %s' "$f" "$ln" "${txt:0:170}")"
    if printf '%s' "$txt" | grep -Eq -- "$SCOPE_CUE"; then
      scoped="${scoped}[scoped]  ${entry}"$'\n'
    else
      unscoped="${unscoped}[UNSCOPED] ${entry}"$'\n'
    fi
  done < <(grep -nEi -- "$PATTERN" "$f" || true)
done

echo "== self-description sweep: blanket claims for human adjudication (not a gate) =="
echo "   defect = unscoped AND contradicted by the corpus / ledger table / check.sh"
echo "   ok     = scoped to a named file, section or list; or true; or a retraction row"
echo
if [ -n "$unscoped" ]; then
  echo "-- [UNSCOPED] review these first (defect candidates) --"
  printf '%s' "$unscoped"
  echo
fi
if [ -n "$scoped" ]; then
  echo "-- [scoped] names its range; verify truth only --"
  printf '%s' "$scoped"
  echo
fi
nu=$(printf '%s' "$unscoped" | grep -c . || true)
ns=$(printf '%s' "$scoped" | grep -c . || true)
echo "swept $((nu + ns)) hit(s): $nu unscoped, $ns scoped."
if [ "$nu" -eq 0 ]; then
  echo "No unscoped blanket claims -- the D1/D2 class is not recurring."
else
  echo "For each [UNSCOPED] hit: keep it if scoped by surrounding context or true;"
  echo "fix or retract it if it is both unscoped and contradicted (re-grep the anchor"
  echo "before editing -- lines shift)."
fi
exit 0