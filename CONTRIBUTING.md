# Contributing

How results get added to this repo, and the rules every contribution obeys.

This repo's job is to determine the true logical status of economics' load-bearing
claims — theorem, identity, empirical generalization, refuted assertion, or blocked
statement — and to record each with machine-checked rigor where it is a theorem. The
[README](README.md) is the public face; this file is the working spec for the loop
that fills it.

## Before you start

This is a Lean 4 + mathlib project; the pinned toolchain is in `lean-toolchain`, and
the README's **check it yourself** section has the exact build and verify commands.
Your proof is real when `bash scripts/check.sh` is green and its axiom audit is clean.
A direct Lean proof is enough to take part — the proof-campaign machinery in step 4 is
for results too deep to prove by hand, not a requirement for contributing.

## The loop

Results are added by a repeatable loop, not by dropping theorems in by hand. The loop
is the repo's method and is meant to be reusable: the same neutral loop, run on a claim
from any school, turns an argument into a checkable result or a recorded refusal. A
claim enters the corpus only by completing these six steps.

1. **Identify or generate** a load-bearing open question.
2. **Check prior art.**
3. **Draft and scope** the formal statement.
4. **Prove or refute** it.
5. **Verify** the result.
6. **Land** it in the corpus.

A claim that has not completed all six steps gets no ledger row, no fold-out, and no
line in the headline count. The queue, the rules, and the gate all exist to keep that
true.

### 1. Identify or generate

A candidate claim enters the loop one of two ways.

**Identify.** The queue is [`docs/austrian-map.md`](docs/austrian-map.md). Rows
labelled **PROVABLE, NOT YET DONE** are the challenge list; **BLOCKED** rows name a
missing library piece and wait for it. The depth here is Austrian and the Austrian
claims are not finished, so new work belongs on that frontier first. The method itself
is school-agnostic — a classical result like minimax already lives in
`Econ/Minimax.lean` — and the map broadens to other traditions once the Austrian ones
are resolved.

**Generate.** The loop is a launchpad, not only a ledger: the machinery that checks a
claim can surface the next one. Four sources, roughly in order of how often they pay:

- *Formalization surfaces hidden assumptions.* Writing a claim down makes its premises
  explicit; ask what follows from a premise nobody had stated.
- *Model variation.* Change one assumption in a formalized model and see what the
  checker says about the result.
- *Counterexample search.* Attack a claimed law. A certified counterexample that bounds
  it — "this holds exactly under condition X" — is a result in its own right.
- *Cross-school comparison.* Two schools disagree; formalize both and isolate the
  assumption difference underneath the disagreement.

Either way, a candidate is not a claim until it is pinned down. Write one sentence
stating what the theorem would say and what it would not say. If you cannot, it is not
ready.

### 2. Check prior art

Before promising that a result is unformalized, search the artifact type, not just the
papers: Lean/Mathlib/Isabelle libraries, arXiv, and this repo's own `Econ/` and
`drafts/` trees. A merged-code grep misses in-flight work. Name the specific theorem
and the specific neighbouring library in [`docs/citations.md`](docs/citations.md); a
gap claim that does not name its neighbours will be refuted by a one-line search.

### 3. Draft and scope

Order, never reordered:

1. Pin the primary-source statement and quote it. A formula you cannot read is never a
   fact — if no legible copy of a source equation exists, the statement carries the
   formula as a **named hypothesis**, and the ledger records it as unverified source
   content.
2. Derive the structure outside Lean, in exact rationals, and pick the sparsest example
   that carries the property.
3. Test-compile the candidate statement in a scratch buffer. Check vacuity: inhabit the
   class you characterize, and confirm an essential side condition is really needed.
4. Judge depth. A claim whose interesting content collapses to a routine argument does
   not justify a research campaign; prove it directly. Reserve campaign machinery for
   genuine depth — multiple non-obvious lemmas, a hard bridge, an open target. Record
   the collapse either way so the scoping decision stays auditable.

### 4. Prove or refute

Two routes, chosen by the depth judgment in step 3.

- **Direct proof** for thin cores. Develop in `drafts/` until sorry-free. `drafts/` is
  outside the build's default targets, so an unfinished claim can never reach the
  ledger, and the headline count stays stable while you churn.
- **A proof-finder campaign** for genuine depth. Freeze the statement as a
  `Challenge.lean`, decompose it into lemmas, and let adversarial workers pursue
  distinct strategies, including counterexample search. Campaign workspaces cannot
  import `Econ.*`, so challenge statements must be self-contained and reuse corpus
  definitions verbatim. Record every dead end.

Refutations count. A certified counterexample that bounds a claim — "this holds exactly
under condition X" — is as valuable as a proof, and a refuted row in the austrian-map
with the defeat named is a result too.

### 5. Verify

- Every declaration ends with `#print axioms`, and the printed set must be a **subset**
  of `[propext, Classical.choice, Quot.sound]`. Axiom-free is the best outcome, not a
  deviation.
- `sorryAx` anywhere means the proof is fake. A `sorry` is a *warning*, not an error, so
  the exit code stays 0 — grep the output, never trust exit status alone.
- For a campaign, the `proof_verify` comparator must return `accepted` with exit code 0.
- Write a negative control per theorem (the negation, or the variant with one premise
  flipped) and check the control itself.

### 6. Land

Landing is a self-description migration, not a `git mv`. A result that is not wired into
the corpus makes no claim the repo makes, and the count and fold-out gates check numbers
and quoted statements but not narrative — so a green gate is not proof the prose is still
true. Do these in order:

1. `git mv drafts/X.lean Econ/X.lean`, which puts the file inside the gate's glob.
2. Run `python3 scripts/prose.py` and treat its failures as the checklist: they name the
   missing fold-out, the missing at-a-glance cell, and the marker to bump.
3. Generate the fold-out fence programmatically from the source with the gate's own
   parser; never hand-transcribe a statement from memory.
4. Update in the same edit: the `<!-- theorem-count -->` marker, a Contents entry, and the
   at-a-glance row `` `Econ/X.lean` (N) ``. The per-file cells must sum to the headline.
5. Add a `docs/ledger.md` section, one row per declaration (name, what it needs, what it
   reads as), citing each by its module-qualified name.
6. Add a `docs/citations.md` record: what was read, what is reconstruction versus encoded,
   and the novelty boundary.
7. Register the module in the root `Econ.lean` (`import Econ.X`). The gate audits the glob
   regardless, but `lake build` compiles only what the root imports.
8. Sweep the README for narrative the result falsifies — every "not proved yet",
   "requires a generalization", or "working on next" that now describes this result.
9. Rescope novelty and prior-art claims so none contradicts the repo's own contents.
10. Re-run `bash scripts/check.sh`, confirm `ALL GATES PASS` and the
    `README claims N, corpus declares N` line, then grep the audit for `sorryAx`.

The `FAIL R* (drafts/Gap*.lean)` lines that print on every clean run are the gate's own
self-test probes firing; confirm they are followed by `self-test OK` /
`counter-control OK` before calling a run red.

## The honesty rules

These are not style suggestions.

- **Nothing is claimed until it has a file and a ledger row.** A theorem that is not in
  the corpus does not exist as far as this repo is concerned.
- **A formula you cannot read is never a fact.** Unreadable source content enters as a
  named hypothesis, recorded as unverified. It is discharged only in a commit that says
  so — no quiet upgrade from assumption to fact.
- **Naming is a claim.** A theorem named for a transition must prove the transition. An
  honest docstring does not save an over-claiming identifier.
- **Corrections stay visible.** Retracted claims are kept with their refutation rather
  than deleted; the deletion destroys the evidence that the correction happened.
- **The gate must pass.** Nothing enters the corpus that `scripts/check.sh` has not
  accepted. Run the gate yourself before you propose a result; a red gate means the work
  is not ready, however good the proofs are.

## The status vocabulary

Every row in `docs/austrian-map.md` carries exactly one of six labels:

| Label | Meaning |
|---|---|
| **PROVED HERE** | a theorem in this repo, with a ledger row and an axiom set |
| **PROVABLE, NOT YET DONE** | precisely statable today and reachable with the pinned library; a task, not an opinion |
| **IDENTITY** | true by definition; formalizing it only stops downstream sloppiness |
| **EMPIRICAL** | its truth depends on facts about institutions and behavior; formalizing it models, does not settle |
| **REFUTED / DISSOLVED** | modern rigorous economics or the source's own text defeats it, with the defeat named |
| **BLOCKED** | the statement is known; the pinned library cannot express or prove it yet, and the missing piece is named |

These six are the status vocabulary the loop consumes. A row that drifts outside them is
a row the engine cannot read.

## The gate

`scripts/check.sh` is the self-testing gate. It audits every `Econ/*.lean` and
`Verified/*.lean` file for kernel errors, `sorry`, `sorryAx`, axioms outside the allowed
set, declaration-count versus audit-count mismatches, stray `axiom` declarations, and
uncitable (private) names. CI runs it on every push
(`.github/workflows/lean_action_ci.yml`). `scripts/prose.py` keeps the README's counts,
fold-outs, and headline honest. Any detector you have never watched fire is not a
detector: the gate plants its own fake failures each run and fails unless they are caught.

## Anti-goals

Worth stating, because they are easy to drift into:

- Not completeness. The map grows by resolving claims, not by covering a field.
- Not maximum theorem count. A result that is true and scoped beats a larger pile of
  loosely-claimed theorems.
- Not adjudicating between economic schools. The repo makes a disagreement precise; it
  does not pick a winner.
- Not formalizing empirical claims as if they were theorems. An **EMPIRICAL** row stays
  empirical.