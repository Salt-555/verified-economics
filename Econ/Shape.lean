/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Malinvestment is not overinvestment: same total outlay, different shape, different fate

Source statement, verbatim (Mises, *Human Action*, 1949, ch. XX §6, printed p. 557; the
simile occurs exactly once in the extracted text, at `ha.txt` lines 30731–30740, under the
running head carrying page 557. Acquisition method in `docs/citations.md`):

> He oversizes the groundwork and the foundations and only discovers later in the progress of
> the construction that he lacks the material needed for the completion of the structure. It
> is obvious that our master-builder's fault was not overinvestment, but an inappropriate
> employment of the means at his disposal.

## The claim this file formalizes, and why `Structure.lean` cannot

"Fault was not overinvestment, but inappropriate employment" separates two things that a
plain budget constraint identifies: **how much** is spent in total, and **when** it is spent.
`Econ/Structure.lean` tests a plan against one lump stock `S` with a single sum, so a plan is
feasible exactly when its total is at most `S`. In that model any two plans with equal totals
have the same fate, necessarily, and the distinction Mises calls the whole content of the
failure cannot be stated. An adversarial reading of that file (deleg_56062e86, task-1, leaf
agent `sa-1-e4e2389a`) found exactly this: "feasibility is pure sum against one lump stock, so
with nonnegative costs equal totals are equally feasible — shape provably collapses into
quantity, the reduction Mises rejects."

This file supplies the missing structure: a dated supply, and feasibility defined by a
**prefix constraint** — cumulative outlay may not exceed cumulative supply at any stage, so
nothing is quietly borrowed from a later stage. Two stages is the smallest setting where the two
ideas separate. It is also a deliberate limit, not a proved economy: the `Supply` record has only
a first-stage and a total field, so an intermediate deadline (the interesting failure at three or
more stages) cannot even be stated here. "Adding stages adds only cases" is a design assumption
of this file, not one of its theorems.

* `prefix_implies_lump` — holds by construction: the dated test's own second clause *is* the lump
  condition, so the proof is that projection. Listed for completeness, not as a result.
* `lump_does_not_imply_prefix` — a plan can fit the total and still be unexecutable.
* `shape_matters` — two plans with **equal totals**, one executable and one not. A fact about dated
  versus undated feasibility. It is **not** the formal content of Mises's "not overinvestment, but
  inappropriate employment" — see the faithfulness section below, which explains why (his builder
  overspends in total; ours does not).
* `lump_cannot_see_shape` — the `lumpOK` instance of the general fact: equal sums, equal verdicts.
  Definitional (Leibniz on `lumpOK`); kept because it names exactly Structure.lean's predicate.
* `total_only_blind` — the general negative proper: *any* test that is a function of the total
  alone cannot separate equal totals.
* `dated_test_can_see_shape` — `shape_matters` repackaged as an equivalence; not an independent
  result, and counted as a declaration only because it is one.

## Faithfulness: where this model is NOT Mises's mechanism

An adversarial reading (`deleg_f51b43f8`, task-1) ruled this file **not a formalization of the
master-builder passage**, and it is right, so the divergence is stated here rather than left for
a reader to catch. Read the sentence above the simile in full (`ha.txt` 30733–30735):

> If this man **overestimates the quantity of the available supply**, he drafts a plan for the
> execution of which the means at his disposal are not sufficient.

Mises's builder fails because the plan's **total exceeds the stock** — a lump error, a plan too
big for the pile, and the pile is a stock on hand with no arrival schedule. The failure mode this
file formalizes is the opposite one: the plan's **total fits** the supply (`lump_does_not_imply_prefix`
witnesses `1 + 0 ≤ 1`) and it is only the **timing** that fails. A prefix/timing violation is our
mechanism, not his; we took the *surrounding* sentence — "not overinvestment, but an inappropriate
employment" — as a licence to model mis-timing, but that sentence in context is about a plan
sized beyond the supply, exactly the lump reading `Structure.lean` gives. So:

* what this file genuinely proves is a fact about **dated vs. undated feasibility** — that
  executability is not a function of total outlay (`shape_matters`, `lump_cannot_see_shape`,
  `total_only_blind`), which is true and independent of any economist;
* what it does **not** prove, and does not claim, is that this is the way Mises's master builder
  (or an Austrian boom) actually fails. His builder's materials arrive up front and there are
  too few; ours has enough in total and gets the calendar wrong.

Naming a file after a Mises sentence it illustrates loosely, rather than formalizes, is the kind
of over-claim this repository exists to catch; the section that made it (README §8) is scoped to
match. Nothing here says
why anyone chose the unexecutable plan. It says only that executability is not a function of
total outlay. That is a "not too much" result. It is **not** a "wrong lines" result in Mises's own
sense: for him "investment in wrong lines, i.e., malinvestment" (ha.txt 30690–30691) means goods
that do not complement one another, which this file models neither — it models a delivery that
arrives too late, not goods that fail to fit together. The dated
supply is given data, and a plan is executable or not against it; no agent is modelled
computing, erring, or being fooled.

The supplies and outlays are unrestricted reals here. Adding nonnegativity would be honest
economics and would not change any of the six results; it is omitted because none of them
needs it, and a hypothesis that is never used would itself be a small dishonesty.
-/

public section

namespace Econ.Shape

/-- A plan: outlay at stage 1 and outlay at stage 2. -/
structure Plan where
  out1 : ℝ
  out2 : ℝ

/-- A dated supply: what is available by stage 1, and what is available in total. -/
structure Supply where
  sup1 : ℝ
  supTotal : ℝ

/-- **The lump test.** A plan fits a stock `S` when its total outlay does not exceed `S`. This
is the feasibility predicate of `Econ/Structure.lean`: one sum against one number. -/
def lumpOK (a : Plan) (S : ℝ) : Prop := a.out1 + a.out2 ≤ S

/-- **The dated test.** A plan is executable against a dated supply when the first stage's
outlay does not exceed the first stage's supply, and cumulative outlay does not exceed
cumulative supply overall. The first clause is the one with no counterpart in a lump test, and it
is the timing constraint — what this file can say about mis-timing (not about Mises's "wrong lines",
which is non-complementarity; see the faithfulness section). -/
def stageOK (a : Plan) (s : Supply) : Prop :=
  a.out1 ≤ s.sup1 ∧ a.out1 + a.out2 ≤ s.supTotal

/-- Projection, not a theorem with content. `stageOK`'s second clause *is* `lumpOK`, so an
executable plan trivially fits the total; the proof is `h.2`. Kept to show the dated test extends
the lump test rather than replacing it, but it holds by construction. -/
theorem prefix_implies_lump {a : Plan} {s : Supply} (h : stageOK a s) : lumpOK a s.supTotal :=
  h.2

/-- **Strictly stronger.** A plan can fit the total and still be unexecutable, because it
wants everything at the first stage while the supply arrives later. Witness: a plan wanting
`1` immediately against a supply of `0` immediately and `1` in total. -/
theorem lump_does_not_imply_prefix :
    ∃ (a : Plan) (s : Supply), lumpOK a s.supTotal ∧ ¬ stageOK a s := by
  refine ⟨⟨1, 0⟩, ⟨0, 1⟩, ?_, ?_⟩
  · show (1 : ℝ) + 0 ≤ 1
    linarith
  · intro h
    exact absurd h.1 (by norm_num)

/-- **Equal totals, opposite fates.** Two plans with the same total outlay, one executable against
the dated supply and one not; only the timing profile separates them. This is the whole content of
the file, and it is a statement about *our* dated/undated distinction — deliberately **not** mapped
onto Mises's builder, who (unlike either plan here) oversizes his total beyond the stock. See the
faithfulness section above; the earlier version of this docstring claimed the builder "spent no more
in total than the one who did not", which inverts Mises's own diagnosis and is removed. -/
theorem shape_matters :
    ∃ (a b : Plan) (s : Supply), a.out1 + a.out2 = b.out1 + b.out2 ∧
      stageOK a s ∧ ¬ stageOK b s := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro h
  exact absurd h.1 (by norm_num)

/-- **The `lumpOK` instance of `total_only_blind`.** Equal totals, equal `lumpOK` verdicts — this
is Leibniz on the definition of `lumpOK` (`sum ≤ S`), not a deep negative. It is the concrete form
of the general `total_only_blind` below, and it is what Structure.lean's feasibility predicate
literally is, so the two files' contrast is visible in one line. -/
theorem lump_cannot_see_shape {a b : Plan} (hsum : a.out1 + a.out2 = b.out1 + b.out2) (S : ℝ) :
    lumpOK a S ↔ lumpOK b S := by
  constructor
  · intro h
    simp only [lumpOK] at h ⊢
    linarith
  · intro h
    simp only [lumpOK] at h ⊢
    linarith

/-- **The general negative, properly stated.** A feasibility test that is a *function of the
total alone* cannot distinguish two plans of equal total, no matter what it computes from that
total: feed it the same number and it returns the same verdict. `lumpOK` is the instance
`fun t => t ≤ S`. This is the statement the header's "under any total-only test" sentence
actually makes, and the reason `stageOK` can do what no total-only test can: it is *not* a function
of the total (it also reads `out1`), which is why `shape_matters` separates the pair. We do not
claim this makes the second `stageOK` clause "necessary" in any proved sense — only that dropping it
would turn `stageOK` into a total-only test, blind by `total_only_blind`. -/
theorem total_only_blind (feasibility : ℝ → Prop) {a b : Plan}
    (hsum : a.out1 + a.out2 = b.out1 + b.out2) :
    feasibility (a.out1 + a.out2) ↔ feasibility (b.out1 + b.out2) := by
  rw [hsum]

/-- **The dated test does see shape.** The same statement with `stageOK` in place of `lumpOK`
is `shape_matters`, packaged as an equivalence so that the contrast above is a contrast between
two theorems rather than between a theorem and a comment. -/
theorem dated_test_can_see_shape :
    ∃ (a b : Plan) (s : Supply), a.out1 + a.out2 = b.out1 + b.out2 ∧
      (stageOK a s ↔ ¬ stageOK b s) := by
  obtain ⟨a, b, s, hsum, ha, hb⟩ := shape_matters
  exact ⟨a, b, s, hsum, ⟨fun _ => hb, fun _ => ha⟩⟩

/-! ## Audit -/

#print axioms prefix_implies_lump
#print axioms lump_does_not_imply_prefix
#print axioms shape_matters
#print axioms lump_cannot_see_shape
#print axioms total_only_blind
#print axioms dated_test_can_see_shape

end Econ.Shape
