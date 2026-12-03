/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# The bricks theorem: cheap money selects a blueprint the savings cannot finish

Source statement, verbatim (Mises, *Human Action*, 1949, ch. XX "Interest, Credit
Expansion, and the Trade Cycle", §6 "The Gross Market Rate of Interest as Affected by
Inflation and Credit Expansion", printed p. 557; the acquisition method is recorded in
`docs/citations.md`, which also records that the analogy is **not** in *The Theory of
Money and Credit* — zero occurrences of "brick" or "builder" there):

> The whole entrepreneurial class is, as it were, in the position of a master-builder
> whose task it is to erect a building out of a limited supply of building materials. If
> this man overestimates the quantity of the available supply, he drafts a plan for the
> execution of which the means at his disposal are not sufficient. He oversizes the
> groundwork and the foundations and only discovers later in the progress of the
> construction that he lacks the material needed for the completion of the structure. It
> is obvious that our master-builder's fault was not overinvestment, but an inappropriate
> employment of the means at his disposal.

## What is encoded, and what is not

The passage makes three separable assertions, and they need different machinery:

1. a plan can be **physically unattainable** while the money to start it exists;
2. the distortion that makes it attractive is a **rate of interest** below the one that
   would keep plans inside the real savings;
3. the harm is **unfinished structure** ("inappropriate employment"), discovered *later*,
   not over-investment.

This file encodes the smallest object carrying all three: one physical good (the stuff
consumed while building), a stock `S` of it, and a menu of dated processes. It is
deliberately not a price model, an equilibrium model or a growth model, so it needs no
Perron-Frobenius layer (why we are not building that is recorded in `docs/ledger.md`).

Two facts are load-bearing and are kept apart, because bundling them hides which one
does the work:

* `select_infeasible_below` — below a threshold interest factor, the present-value
  ranking prefers the process the savings cannot complete. The rate channel.
* `feasible_menu_is_safe` — if the chooser is restricted to processes the savings can
  complete, whatever he chooses is completable, **at any rate**. So the low rate is not
  the injury on its own; it matters because credit makes the nominal constraint
  non-binding and lets the builder *start* what he cannot finish. Drop that second
  theorem and what remains is a remark about discounting with no economics in it.

Numbers are the smallest found by exhaustive search in exact rational arithmetic
(`drafts/bricks_rate.py`, `drafts/BRICKS-NOTES.md`). The crossing computed numerically
there as `(2 - R) / R²` is proved here instead of sampled.

No claim is made that the Austrian business-cycle *idea* is absent from the literature;
the claim is only about this machine-checked statement, bounded by the novelty survey in
`docs/citations.md`.
-/

public section

open BigOperators Finset

namespace Structure

/-! ## Present value of a dated process -/

/-- A process completing in one stage: costs `c` of the single physical good at that
stage, pays `V` at completion. -/
noncomputable def pv1 (V c R : ℝ) : ℝ := V / R - c / R

/-- A process completing in two stages: costs `c₁` at the first stage and `c₂` at the
second, pays `V` at completion. Discounting by the interest factor `R`, in the same
dated-input style as `Reswitching.unitCost`. -/
noncomputable def pv2 (V c₁ c₂ R : ℝ) : ℝ := V / R ^ 2 - (c₁ / R + c₂ / R ^ 2)

/-- The safe process: `A`, one stage, cost 1, payoff 1. -/
noncomputable def pvA (R : ℝ) : ℝ := pv1 1 1 R

/-- The blueprint the savings cannot finish: `B`, two stages, one unit at each, payoff 3.
-/
noncomputable def pvB (R : ℝ) : ℝ := pv2 3 1 1 R

/-- The closed form the search found numerically: with unit costs, present value is one
linear factor over `R²`. -/
theorem pv2_unit_cost (V R : ℝ) (hR : R ≠ 0) : pv2 V 1 1 R = (V - 1 - R) / R ^ 2 := by
  unfold pv2
  field_simp [hR]
  ring

/-! ## The witness: one unit of savings, two blueprints -/

/-- `A` is affordable out of one unit. -/
theorem A_feasible : (1 : ℝ) ≤ 1 := le_refl 1

/-- `B` is not. Two dated unit costs against one unit of savings: the shortfall is one
unit of the physical good, and no amount of money creates it. -/
theorem B_infeasible : ¬ ((1 : ℝ) + 1 ≤ 1) := by norm_num

/-- **`A` is indifferent to the interest rate.** Cost and payoff both fall at the first
stage, so its present value is identically zero: the rate can never make the
affordable process look better or worse than it is. This is why the distortion bites. -/
theorem pvA_zero (R : ℝ) : pvA R = 0 := by
  unfold pvA pv1
  ring

/-- **The bricks curve.** `B`'s present value is `(2 - R) / R²`: positive below the
interest factor 2, zero at 2, negative above it. Exactly one crossing. -/
theorem pvB_closed_form (R : ℝ) (hR : R ≠ 0) : pvB R = (2 - R) / R ^ 2 := by
  rw [pvB, pv2_unit_cost (3 : ℝ) R hR]
  norm_num

/-- **Cheap money selects the unfinishable blueprint.** For every interest factor from 1
up to but excluding 2, the present-value ranking prefers `B` — the process that needs
two units of a good of which the economy has one. -/
theorem select_infeasible_below (R : ℝ) (hR : (1 : ℝ) ≤ R) (hR2 : R < 2) :
    pvA R < pvB R := by
  have hRpos : (0 : ℝ) < R := by linarith
  have hR : R ≠ 0 := ne_of_gt hRpos
  rw [pvA_zero, pvB_closed_form R hR]
  exact div_pos (by linarith) (pow_pos hRpos 2)

/-- The threshold itself: at the interest factor 2 the two blueprints are equally
attractive, and this is the only place they are. -/
theorem crossing_unique (R : ℝ) (hR : (0 : ℝ) < R) : pvB R = pvA R ↔ R = 2 := by
  rw [pvB_closed_form R (ne_of_gt hR), pvA_zero]
  field_simp [pow_ne_zero 2 (ne_of_gt hR)]
  constructor <;> intro h <;> linarith

/-! ## The illusion is what does the damage -/

/-- **Restrict the menu and the rate stops mattering.** If the chooser may only pick from
the processes the savings can actually complete, then whatever he prefers is completable
— for any objective `obj` and any interest factor whatsoever. There is no boom available
on a safe menu: the injury is the availability of money to begin an unsustainable
process, not the number printed on the loan. -/
theorem feasible_menu_is_safe {P : Type} [Fintype P] (feasible : P → Prop)
    [inst : DecidablePred feasible] (obj : P → ℝ) (hnon : ∃ p, feasible p) :
    ∃ p, feasible p ∧ ∀ q, feasible q → obj p ≥ obj q := by
  classical
  let s : Finset P := filter (fun p => feasible p) univ
  obtain ⟨p, hp⟩ := hnon
  have hs : s.Nonempty := ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩⟩
  obtain ⟨m, hm, hmax⟩ := exists_max_image s (fun p => obj p) hs
  exact ⟨m, (mem_filter.mp hm).2, fun q hq => hmax q (mem_filter.mpr ⟨mem_univ q, hq⟩)⟩

/-! ## Later discovery sinks more -/

/-- Goods consumed by a build that stalls are monotone in the stage at which the
shortfall is discovered: running longer before the halt burns at least as much of the
physical good. Mises's builder halts the site the moment he learns the count; this is
why the moment is not neutral. -/
theorem sunk_monotone (costs : ℕ → ℝ) (hc : ∀ n, 0 ≤ costs n) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    (Finset.range d₁).sum costs ≤ (Finset.range d₂).sum costs :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr fun _ hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx h))
    fun _ _ _ => hc _

/-! ## Audit -/

#print axioms A_feasible
#print axioms B_infeasible
#print axioms pv2_unit_cost
#print axioms pvA_zero
#print axioms pvB_closed_form
#print axioms select_infeasible_below
#print axioms crossing_unique
#print axioms feasible_menu_is_safe
#print axioms sunk_monotone

end Structure
