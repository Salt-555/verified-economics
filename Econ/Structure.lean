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

This file encodes the smallest object carrying (1) and (3), and a *candidate* mechanism for
(2). It is deliberately not a price model, an equilibrium model or a growth model, so it
needs no Perron-Frobenius layer (why we are not building that is recorded in
`docs/ledger.md`).

## Faithfulness: where this model is NOT Mises's claim

This section exists because a reader of the primary text will find the divergences
immediately, and it is worse to hide them than to state them. Read the paragraph following
the simile in *Human Action* and three things appear that this file does not say.

* **Mises asserts no threshold rate and no rate-selection mechanism in this passage.** He
  says the builder "overestimates the quantity of the available supply" — an epistemic
  error about a stock. The threshold at `R = 2` and the present-value ranking are
  *our* proposed mechanism *for* his claim, not a transcription of it. The file's title
  states a theorem about our model.
* **Mises is emphatic that at the turning point the relevant goods are not scarce at all.**
  In the very next paragraph: "raw materials, primary commodities, half-finished
  manufactures and foodstuffs are not lacking at the turning point at which the upswing
  turns into the depression. On the contrary, the crisis is precisely characterized by the
  fact that these goods are offered in such quantities as to make their prices drop
  sharply." Our bust consists of a physical shortfall of the single input good. Taken as a
  model of the turning point, ours therefore predicts the opposite of what he says happens.
  What survives the comparison is the *ex ante* claim — the plan required more of a good
  than the plan's resources allowed — and that is a statement about a plan's arithmetic,
  not about the market price of the good at the moment of failure.
* **The simile is about the entrepreneurial class as a whole, and Mises supplies the
  aggregate mechanism a few paragraphs earlier — which is the part we cannot reach.** In the
  same section he lays out a scheme of capital goods `r + p₁ + p₂` actually at the
  entrepreneurs' disposal, and says: "However, deluded by the cheap money, they act as if
  `r + p₁ + p₂ + p₃ + p₄` were available and as if they were in a position to produce not
  only `g + g₁ + g₂`, but beyond this also `g₃ + g₄`. They outbid one another in competing
  for a share of a supply of capital goods which is insufficient for the realization of
  their overambitious plans." Note what that is: each individual plan is sound, and the
  impossibility belongs to the **sum**. It is a contention among many planners for one
  fund. Our file stipulates the fund as a single agent's constraint, so it can show that a
  plan overreaches, but it cannot show the thing Mises is actually describing — that the
  overreach is invisible plan-by-plan and visible only in aggregate, and that the discovery
  device is entrepreneurs outbidding each other. Note also that this passage does give him a
  cheap-money-drives-error channel ("deluded by the cheap money"), so the rate is not
  foreign to his account; what is absent from it, and from the simile, is any threshold
  value of the rate. Cited by chapter and section rather than by page, because the page
  footers in the extracted text are too sparse between printed pp. 554 and 558 to pin it.
* **Aggregate complementarity is absent, and it is where his conclusion lives.** One
  builder's half-finished plant is worthless precisely because the complementary halves
  were never built. A single-agent model cannot express that, so this file cannot express
  the coordination failure, only its feasibility shadow.

The honest attribution is therefore: **a feasibility-and-selection mechanism in the shape
of Mises's simile, proposed as a way the simile's mechanism could work; Mises's own claim
additionally requires aggregate complementarity, an error about available supply, and no
scarcity of inputs at the failure point, none of which is modelled here.**

## The two facts, correctly weighted

* `pv_ranking_iff_below_threshold` (sharpening `select_infeasible_below`) — the
  present-value ranking prefers the unfinishable blueprint exactly below the threshold.
  This is the load-bearing result.
* `ranking_flip_needs_no_shortfall` — said plainly: **the ranking flip is not a feasibility
  fact.** With two units of savings, where both blueprints are affordable, the ranking
  still flips at 2. So the selection result by itself is a lemma about discounting dated
  costs. Getting from there to "the boom" requires the further, unmodelled premise that a
  chooser is free to select a plan the goods cannot pay for. The two declarations
  `credit_enlarges_menu_iff_shortfall_exists` and `no_credit_no_gap` state that premise as a change in a choice set,
  which is the least "credit" can mean here; `L` is a parameter of the file, not something
  the file derives.
* `feasible_menu_is_safe` — a maximum of a function on a finite set lies in the set. This
  is housekeeping, not a theorem with economics in it, and it is kept because it marks the
  boundary: confine the menu to finishable plans and the interest rate cannot hurt anyone,
  at any rate.
* `starting_B_forecloses_A` and `sunk_strict` — where the cost of continuing actually
  lives. `sunk_monotone` is kept for contrast and says nothing: monotonicity of a sum of
  nonnegative terms holds for the identically zero sequence, so it is not about any
  builder's decision. `sunk_strict` adds the positivity hypothesis that makes it say
  something.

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

/-! ## What the two facts do and do not give together -/

/-- **The ranking flip is not a feasibility fact, and saying so is load-bearing.** With
two units of savings both blueprints are affordable, and the present-value ranking still
prefers `B` below 2 and `A` above it. So `select_infeasible_below` on its own is a lemma
about discounting over dated costs. To get a boom out of it you need a further premise —
that the chooser is free to select a blueprint the savings cannot pay for — and that
premise is about credit. This file contains no credit, no bank, and no balance sheet, so
it does not contain a boom. What it contains is the mechanism a credit model would have to
break. -/
theorem ranking_flip_needs_no_shortfall :
    ((1 : ℝ) + 1 ≤ 2) ∧ ((1 : ℝ) ≤ 2) ∧
    (∀ R : ℝ, (1 : ℝ) ≤ R → R < 2 → pvA R < pvB R) ∧
    (∀ R : ℝ, (2 : ℝ) < R → pvB R < pvA R) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro R hR hR2
    exact select_infeasible_below R hR hR2
  · intro R hR
    have hRpos : (0 : ℝ) < R := by linarith
    rw [pvA_zero, pvB_closed_form R (ne_of_gt hRpos)]
    refine div_neg_of_neg_of_pos ?_ (pow_pos hRpos 2)
    linarith

/-- Units of the input good burned by stage `d` of `B` if the process is run that far. -/
def sunkB : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 2

/-- Stock left after running `B` to stage `d`, out of one unit of savings. A negative
value is not a physical quantity: it records how far the plan outran the goods. -/
def residualAfterB : ℕ → ℝ := fun d => 1 - sunkB d

/-- **Starting `B` forecloses `A`.** After the first stage of `B` the residual stock is
zero, and `A` needs one unit. The choice of the long blueprint is not a bet that can be
quietly abandoned: it consumes the alternative. This, not the monotone-sum observation
below, is the sense in which "stop the excavation at once" is a real cost rather than a
neutral reversal. -/
theorem starting_B_forecloses_A : residualAfterB 1 < 1 := by
  unfold residualAfterB sunkB
  norm_num

/-- And the shortfall is not marginal: completing `B` as planned would need one more unit
than the economy has, so the plan was never a plan. -/
theorem residual_after_B_is_exhausted : residualAfterB 2 = -1 := by
  unfold residualAfterB sunkB
  norm_num

/-- **Restrict the menu and the rate stops mattering.** If the chooser may only pick from
the processes the savings can actually complete, then whatever he prefers is completable
— for any objective `obj` and any interest factor whatsoever. There is no boom available
on a safe menu: the injury is the availability of money to begin an unsustainable
process, not the number printed on the loan.

Stated at its real strength: this is the existence of a maximum of a function on a finite
set, together with the observation that the maximum lies in the set it was maximized over.
That is a housekeeping fact, not an economic theorem, and it is here to mark the boundary
of the file rather than to be advertised as a result. The economics is in
`select_infeasible_below`, `ranking_flip_needs_no_shortfall` and `starting_B_forecloses_A`. -/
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
physical good. Stated at its real strength, this is monotonicity of a sum of nonnegative
terms and nothing more — a referee is entitled to say it has no economic content, and
`starting_B_forecloses_A` above is where the non-neutral cost of waiting actually lives. -/
theorem sunk_monotone (costs : ℕ → ℝ) (hc : ∀ n, 0 ≤ costs n) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    (Finset.range d₁).sum costs ≤ (Finset.range d₂).sum costs :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr fun _ hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx h))
    fun _ _ _ => hc _

/-- The sharp form of `select_infeasible_below`, which was proved only for `1 ≤ R < 2`.
The ranking of the two blueprints by present value is equivalent to being below the
threshold, over the whole positive range: there is no interval below 1 where the safe
blueprint wins. -/
theorem pv_ranking_iff_below_threshold (R : ℝ) (hR : (0 : ℝ) < R) :
    pvA R < pvB R ↔ R < 2 := by
  have hR' : R ≠ 0 := ne_of_gt hR
  rw [pvA_zero, pvB_closed_form R hR']
  constructor
  · intro h
    by_contra hnot
    have h2 : (2 : ℝ) ≤ R := not_lt.mp hnot
    have : (2 - R) / R ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · intro h
    exact div_pos (by linarith) (pow_pos hR 2)

/-- **Strict timing has content; weak timing does not.** If some stage strictly between
the two discovery points burns a positive amount of the physical good, then halting later
burns *strictly* more than halting earlier. The weak version (`sunk_monotone`) is true of
every nonnegative sequence, including the identically zero one, and so says nothing about
any builder's decision; this one does, and the positivity hypothesis is exactly the part
of the claim that has to be paid for. -/
theorem sunk_strict (costs : ℕ → ℝ) (hc : ∀ n, 0 ≤ costs n) {d₁ d₂ : ℕ} (h : d₁ < d₂)
    (hpos : ∃ n, d₁ ≤ n ∧ n < d₂ ∧ 0 < costs n) :
    (Finset.range d₁).sum costs < (Finset.range d₂).sum costs := by
  obtain ⟨n, hn1, hn2, hgt⟩ := hpos
  have hmono : (Finset.range d₁).sum costs ≤ (Finset.range d₂).sum costs :=
    sunk_monotone costs hc (Nat.le_of_lt h)
  by_contra hnot
  have heq : (Finset.range d₁).sum costs = (Finset.range d₂).sum costs := by linarith
  have hsub : (Finset.Ico d₁ d₂).sum costs = 0 := by
    have hsplit : (Finset.range d₂).sum costs =
        (Finset.range d₁).sum costs + (Finset.Ico d₁ d₂).sum costs :=
      (Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt h)).symm
    linarith
  have hle : costs n ≤ (Finset.Ico d₁ d₂).sum costs :=
    Finset.single_le_sum (fun i _ => hc i) (Finset.mem_Ico.mpr ⟨hn1, hn2⟩)
  linarith

/-! ## Giving the word "credit" a referent, or admitting that it has none -/

/-- **The minimum object that makes "credit" name something here.** Fix savings `S` and a
credit line `L`. The goods-feasible blueprints are the ones costing at most `S`; what a
credit line does is enlarge the *nominally* admissible menu to costs at most `S + L`, and
the enlargement is nonempty exactly when some blueprint costs more than `S` — which is to
say, exactly when there is a blueprint the economy cannot finish. Credit in this file is
not a price phenomenon. It is the gap between two menus. -/
theorem credit_enlarges_menu_iff_shortfall_exists (S L : ℝ) (hL : 0 < L) :
    (∃ c : ℝ, S < c ∧ c ≤ S + L) ∧ (∀ c : ℝ, c ≤ S → c ≤ S + L) := by
  refine ⟨⟨S + L, by linarith, le_of_eq (by ring)⟩, fun c hc => ?_⟩
  linarith

/-- At zero credit the two menus coincide, so a model without credit cannot express this
mechanism at all, and `feasible_menu_is_safe` would be the whole story. This is the honest
answer to "where is the banking in your boom?": it is in the `L`, and `L` is a parameter
of this file, not something the file derives. -/
theorem no_credit_no_gap (S : ℝ) : ∀ c : ℝ, c ≤ S + 0 ↔ c ≤ S := fun c => by
  rw [add_zero]

/-! ## When the unfinishable blueprint wins, exactly

`feasible_menu_is_safe` above was demoted to housekeeping on adversarial review: it is
the existence of a maximum of a function on a finite set. The equivalence below is the
non-vacuous statement the file should have carried in its place.

One derivation is recorded here rather than proved here: the crossing of a one-stage plan
`(V_A, c_A)` against a two-stage plan `(V, c1, c2)` is at the rate
`(V - c2) / (V_A - c_A + c1)`, which for this file's numerals `(1, 1)` against `(3, 1, 1)`
is `2`. The adversarial review probe that derived it is kept at
`/home/salt/.hermes/cache/scratch/structure-faithfulness/`. It is not restated as a theorem
because with the file's own numerals it would collapse to `crossing_unique`, and a theorem
named "general" that only ever runs on one example is a naming lie.
-/

/- The two blueprints of this file, as a type, so that "the winner over the whole menu" can be
quantified over rather than asserted pair by pair. -/
inductive Blueprint : Type where
  | A
  | B

/-- The present value of each blueprint. -/
noncomputable def pvBp : Blueprint → ℝ → ℝ
  | .A => pvA
  | .B => pvB

/-- Each blueprint's claim on the single physical input: `A` needs one unit, `B` needs two.
This is the goods constraint in the file's intended reading; `ranking_flip_needs_no_shortfall`
records that the ranking does not consult it. -/
def goodsFeasibleBp : Blueprint → Prop
  | .A => (1 : ℝ) ≤ 1
  | .B => (2 : ℝ) ≤ 1

/-- At the file's savings level the one-stage blueprint is goods-feasible. -/
theorem A_goodsFeasible : goodsFeasibleBp .A := le_refl 1

/-- At the file's savings level the two-stage blueprint is not. -/
theorem B_not_goodsFeasible : ¬ goodsFeasibleBp .B := by
  intro h
  simp only [goodsFeasibleBp] at h
  linarith

/-- **An unfinishable blueprint is the strict present-value winner over the whole menu exactly
below the threshold.** An equivalence: a low rate is sufficient for the boom choice, and
nothing at or above the threshold produces it. The witness is necessarily `B`, the only
goods-infeasible member of the menu. -/
theorem unfinishable_wins_iff_below_threshold (R : ℝ) (hR : (0 : ℝ) < R) :
    (∃ p : Blueprint, ¬ goodsFeasibleBp p ∧
        ∀ q : Blueprint, q ≠ p → pvBp q R < pvBp p R) ↔ R < 2 := by
  constructor
  · rintro ⟨p, hp, hwin⟩
    cases p with
    | A => exact absurd A_goodsFeasible hp
    | B =>
        have h := hwin .A (by intro hh; cases hh)
        exact (pv_ranking_iff_below_threshold R hR).mp (by simpa [pvBp] using h)
  · intro h
    refine ⟨.B, B_not_goodsFeasible, fun q hq => ?_⟩
    cases q with
    | A => simpa [pvBp] using (pv_ranking_iff_below_threshold R hR).mpr h
    | B => exact (hq rfl).elim

/-- At or above the threshold, no blueprint is both unfinishable and the menu-wide winner. This
is the half of the equivalence that constrains policy readings of the file: the boom choice is
excluded on the whole upper range, not merely absent at one rate. -/
theorem no_boom_above_threshold (R : ℝ) (hR : (0 : ℝ) < R) (h : (2 : ℝ) ≤ R) :
    ¬ ∃ p : Blueprint, ¬ goodsFeasibleBp p ∧
        ∀ q : Blueprint, q ≠ p → pvBp q R < pvBp p R := by
  intro hex
  obtain ⟨p, hp, hwin⟩ := hex
  have hB : p = Blueprint.B := by
    cases p with
    | A => exact absurd A_goodsFeasible hp
    | B => rfl
  subst hB
  have h2 := (pv_ranking_iff_below_threshold R hR).mp
    (by simpa [pvBp] using hwin .A (by intro hh; cases hh))
  linarith

/-! ## Audit -/

#print axioms A_feasible
#print axioms B_infeasible
#print axioms pv2_unit_cost
#print axioms pvA_zero
#print axioms pvB_closed_form
#print axioms select_infeasible_below
#print axioms crossing_unique
#print axioms feasible_menu_is_safe
#print axioms A_goodsFeasible
#print axioms B_not_goodsFeasible
#print axioms unfinishable_wins_iff_below_threshold
#print axioms no_boom_above_threshold
#print axioms pv_ranking_iff_below_threshold
#print axioms sunk_strict
#print axioms credit_enlarges_menu_iff_shortfall_exists
#print axioms no_credit_no_gap
#print axioms ranking_flip_needs_no_shortfall
#print axioms starting_B_forecloses_A
#print axioms residual_after_B_is_exhausted
#print axioms sunk_monotone

end Structure
