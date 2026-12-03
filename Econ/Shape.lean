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
nothing is quietly borrowed from a later stage. Two stages is the whole phenomenon; adding
stages adds cases, not content.

* `prefix_implies_lump` — the dated test is at least as strong as the lump test.
* `lump_does_not_imply_prefix` — and strictly stronger: a plan can fit the total and still be
  unexecutable.
* `shape_matters` — two plans with **equal totals**, one executable and one not. This is the
  formal content of "not overinvestment, but inappropriate employment".
* `lump_cannot_see_shape` — the general negative: under a total-only test, equal totals get
  equal fates. The lump test is not merely unpatched in `Structure.lean`, it is incapable of
  expressing the claim.
* `dated_test_can_see_shape` — the same contrast, stated as a theorem rather than a remark.

## What is NOT claimed

No credit, no money, no interest rate, no actor, no belief, no error theory. Nothing here says
why anyone chose the unexecutable plan. It says only that executability is not a function of
total outlay, which is the minimum content of "wrong lines rather than too much". The dated
supply is given data, and a plan is executable or not against it; no agent is modelled
computing, erring, or being fooled.

The supplies and outlays are unrestricted reals here. Adding nonnegativity would be honest
economics and would not change any of the five results; it is omitted because none of them
needs it, and a hypothesis that is never used would itself be a small dishonesty.
-/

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
cumulative supply overall. The first clause is the one that has no counterpart in a lump test,
and it is where "wrong lines" lives. -/
def stageOK (a : Plan) (s : Supply) : Prop :=
  a.out1 ≤ s.sup1 ∧ a.out1 + a.out2 ≤ s.supTotal

/-- Prefix feasibility is at least as strong as the lump test: a plan executable against a
dated schedule cannot exceed total supply. The dated test is a real tightening, not a
reformulation. -/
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

/-- **The distinction Mises needs.** Two plans with the same total outlay, one executable
against the dated supply and one not. Nothing about quantity separates them; only the timing
profile does. This is "our master-builder's fault was not overinvestment, but an inappropriate
employment of the means at his disposal" rendered as a theorem: the builder who oversizes the
groundwork and foundations has spent no more in total than the one who did not. -/
theorem shape_matters :
    ∃ (a b : Plan) (s : Supply), a.out1 + a.out2 = b.out1 + b.out2 ∧
      stageOK a s ∧ ¬ stageOK b s := by
  refine ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, by norm_num, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro h
  exact absurd h.1 (by norm_num)

/-- **Why the lump test cannot be patched into expressing this.** Under a total-only predicate,
two plans with equal totals always have the same fate: the predicate is a function of the sum,
so it is blind to the profile by construction. This is the negative result that makes `stageOK`
necessary rather than decorative, and it concedes the objection to `Structure.lean` in the same
breath that it answers it. -/
theorem lump_cannot_see_shape {a b : Plan} (hsum : a.out1 + a.out2 = b.out1 + b.out2) (S : ℝ) :
    lumpOK a S ↔ lumpOK b S := by
  constructor
  · intro h
    simp only [lumpOK] at h ⊢
    linarith
  · intro h
    simp only [lumpOK] at h ⊢
    linarith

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
#print axioms dated_test_can_see_shape

end Econ.Shape
