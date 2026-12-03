/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The arithmetic of "the impossibility is in the sum"

Source statement, verbatim (Mises, *Human Action*, 1949, ch. XX "Interest, Credit
Expansion, and the Trade Cycle", §6 "The Gross Market Rate of Interest as Affected by
Inflation and Credit Expansion"; cited by chapter and section rather than by printed page
because the page footers in the `pdftotext` copy run from 554 to 558 with nothing between,
so the approximate page cannot be pinned from this extract. The locator and the extraction
method are recorded in `docs/citations.md`):

> The total amount of capital goods which are at the entrepreneurs' disposal and with
> regard to which they are free to make plans is `r + p₁ + p₂`. However, deluded by the
> cheap money, they act as if `r + p₁ + p₂ + p₃ + p₄` were available and as if they were in
> a position to produce not only `g + g₁ + g₂`, but beyond this also `g₃ + g₄`. They outbid
> one another in competing for a share of a supply of capital goods which is insufficient
> for the realization of their overambitious plans.

## Why this is a separate file from `Econ/Structure.lean`

`Structure.lean` formalizes a *single* plan overreaching its resources, and its own header
records that this is where it stops being faithful to Mises: what he asserts is that the
impossibility belongs to the **sum** of plans each of which is sound taken by itself, and
that the discovery device is planners outbidding one another. That assertion has an
arithmetic core, and the arithmetic core is all this file claims. Nothing here is a theory
of the boom. It is the part of the boom story that is arithmetic, separated from the part
that is not.

The separation matters because it tells you what a price can and cannot fix. Every
declaration below is about a bound on a **sum**. A per-plan cap — which is what a price
paid per project delivers, if it delivers anything — is sufficient for the aggregate only
when it caps each plan at a share of the fund, and is vacuous when it caps each plan at the
whole fund. `per_plan_cap_at_the_whole_fund_is_not_enough` states both halves side by side.
Whether the interest rate shrinks plans in the first sense or the second is an empirical
question about a demand-for-funds function, and this file has none, so it does not answer
it. Saying which question is unanswered is the useful output.

## What is NOT claimed

* No claim that entrepreneurs are deceived, or that anyone is at fault. The declarations
  say: a family of plans can be jointly impossible while every member is individually
  possible, and can remain so even when each member is strictly smaller than the whole
  fund. Whether anyone is blameworthy for that is not a mathematical question.
* No claim that the aggregate is large, or that the plans are many. The witnesses use two
  and three planners.
* No claim that credit expansion is the source of the extra plans. In
  `delusion_needs_no_oversized_plan` the enlarged perceived fund `F + L` appears only as a
  bound that the plans comfortably satisfy; the plans are individually affordable under the
  *real* fund `F` too, which is the whole point.
* No theory of discovery. Mises's "they outbid one another" is a process; the bidding
  process is not modelled here in any form.
-/

public section

namespace Econ.Aggregate

/-- **The core arithmetic.** With a fund of `F` and three planners, it is possible for each
plan to use a strictly positive amount and *strictly less than the whole fund*, and yet for
the three plans together to exceed the fund. No planner's plan is too large; the excess is a
property of the list. This is the sense in which Mises's impossibility belongs to the sum.

Witness: each plan takes `3F/4`, so the fund covers any one of them more than once over. -/
theorem individually_undersized_sum_exceeds (F : ℝ) (hF : (0 : ℝ) < F) :
    ∃ p : Fin 3 → ℝ, (∀ i, 0 < p i ∧ p i < F) ∧ F < p 0 + p 1 + p 2 :=
  ⟨fun _ => 3 * F / 4, fun i => ⟨by linarith, by linarith⟩, by linarith⟩

/-- **The sufficient condition, and what it costs.** If each of `n` planners is capped at a
`1/n` share of the fund, the plans cannot overflow it. This is the only per-plan rule in
this file that protects the aggregate, and note what it costs: each planner's cap depends on
how many planners there are. A rule a planner can apply alone, without knowing `n`, is
exactly the kind of rule a price is supposed to be, and the next declaration shows that the
natural such rule fails. -/
theorem fair_division_is_feasible {n : ℕ} (hn : 0 < n) (F : ℝ) (hF : (0 : ℝ) ≤ F)
    (p : Fin n → ℝ) (hp : ∀ i, p i ≤ F / n) : Finset.univ.sum p ≤ F := by
  have hne : (n : ℝ) ≠ 0 := by positivity
  calc Finset.univ.sum p ≤ Finset.univ.sum (fun _ : Fin n => F / n) :=
      Finset.sum_le_sum fun i _ => hp i
    _ = (n : ℝ) * (F / n) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = F := by field_simp [hne]

/-- **The contrast, in one statement.** Capping each of two plans at the *whole* fund — the
cap a per-project price would impose if it bound at all — does not protect the fund, while
capping each at half of it does. Both halves are needed to see the shape of the problem: the
aggregate constraint is a constraint on a sum, and a bound that each plan can satisfy
separately protects nothing unless it is a bound on a share. -/
theorem per_plan_cap_at_the_whole_fund_is_not_enough (F : ℝ) (hF : (0 : ℝ) < F) :
    (∃ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ F) ∧ F < p 0 + p 1) ∧
    (∀ p : Fin 2 → ℝ, (∀ i, p i ≤ F / 2) → p 0 + p 1 ≤ F) := by
  refine ⟨⟨fun _ => F, fun _ => ⟨hF.le, le_refl F⟩, by linarith⟩, fun p hp => ?_⟩
  linarith [hp 0, hp 1]

/-- **Delusion needs no oversized plan.** Let `F` be the real fund and `L` the credit that
makes the entrepreneurs reckon with `F + L`. Then the plans can be chosen so that each is
individually affordable under the *real* fund, each is admissible under the enlarged figure
they are acting on, and the plans together still exceed the real fund.

That is the structure Mises's paragraph describes, and notice which premises it does not
need: no plan is too big, no plan violates the perceived constraint, and the shortfall does
not appear in any single plan at all. Adding credit to the planners' arithmetic enlarges
what each may plan while leaving the fund alone — which is why, in this file, credit is a
fact about a sum rather than a fact about a price. -/
theorem delusion_needs_no_oversized_plan (F L : ℝ) (hF : (0 : ℝ) < F) (hL : (0 : ℝ) < L) :
    ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i ∧ p i ≤ F) ∧ (∀ i, p i ≤ F + L) ∧
      F < p 0 + p 1 :=
  ⟨fun _ => 3 * F / 4, fun i => ⟨by linarith, by linarith⟩, fun i => by linarith,
    by linarith⟩

/-- **The marginal plan.** A set of plans can be jointly feasible, and then one more plan —
again individually affordable, strictly smaller than the whole fund, and sound judged by
itself — makes the set infeasible. Nothing about the earlier plans had to change. This is
the shape of an expansion in which each new project looks fine: the failure is a property of
the enlarged list, and no inspection of a single member of it reveals anything.

Witness: two plans of `F/3` each, feasible at total `2F/3`, then a third of `F/2`. -/
theorem one_more_sound_plan_can_break_the_fund (F : ℝ) (hF : (0 : ℝ) < F) :
    ∃ p : Fin 2 → ℝ, ∃ q : ℝ, (∀ i, 0 < p i ∧ p i ≤ F) ∧ 0 < q ∧ q < F ∧
      p 0 + p 1 ≤ F ∧ F < p 0 + p 1 + q :=
  ⟨fun _ => F / 3, F / 2, fun i => ⟨by linarith, by linarith⟩, by linarith,
    by linarith, by linarith, by linarith⟩

/-- **No single plan is the culprit.** There is a list of plans overflowing the fund such
that *removing any one of them* leaves the remaining two inside it. The shortfall is
located in no member: a planner auditing a single plan, even against the whole fund, finds nothing wrong.
Each plan here uses `2F/5`: the three together need `6F/5 > F`, while any two need
`4F/5 ≤ F`. The three pairwise bounds below are literally "remove plan 2", "remove plan
1", "remove plan 0".

The commentary belongs in the open. A planner deciding whether *his* plan is affordable
faces the condition `p ≤ F`, and that condition is satisfied by every plan in this theorem
and in `delusion_needs_no_oversized_plan`. The condition that decides whether everyone gets
what they planned is a condition on the sum, which no planner can check plan by plan. That
gap — between the constraint each agent can verify and the constraint that determines the
outcome — is the whole content of the outbidding paragraph. What is *not* proved here,
because this file has no agents and only sums, is any claim about what a planner could have
known. -/
theorem removing_any_single_plan_repairs_it (F : ℝ) (hF : (0 : ℝ) < F) :
    ∃ p : Fin 3 → ℝ, (∀ i, 0 < p i ∧ p i ≤ F) ∧ F < p 0 + p 1 + p 2 ∧
      p 0 + p 1 ≤ F ∧ p 0 + p 2 ≤ F ∧ p 1 + p 2 ≤ F :=
  ⟨fun _ => 2 * F / 5, fun i => ⟨by linarith, by linarith⟩, by linarith, by linarith,
    by linarith, by linarith⟩

/-! ## Audit -/

#print axioms individually_undersized_sum_exceeds
#print axioms fair_division_is_feasible
#print axioms per_plan_cap_at_the_whole_fund_is_not_enough
#print axioms delusion_needs_no_oversized_plan
#print axioms one_more_sound_plan_can_break_the_fund
#print axioms removing_any_single_plan_repairs_it

end Econ.Aggregate
