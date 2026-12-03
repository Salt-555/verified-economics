/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module

public import Mathlib

/-!
# Ricardo's comparative advantage, production side

Source: David Ricardo, *On the Principles of Political Economy and Taxation*
(1817), ch. VII "On Foreign Trade". Quoted coefficients appear literally in the
instantiations at the bottom of the file, so the numbers can be checked against
the text.

Two general results, both purely algebraic:

1. `labourSaving` — the reallocation Ricardo's numbers perform: with the
   comparative-advantage ordering in force, shifting labour from English wine
   into English cloth and from Portuguese cloth into Portuguese wine, in the
   exact proportion that leaves cloth output untouched, strictly raises wine
   output.
2. `mutualUnattainability` — the terms-of-trade interval. An exchange is mutually
   beneficial exactly when the terms of trade sit strictly between the two
   countries' autarky cost ratios, and Ricardo's own table puts a 1-for-1
   exchange inside that interval.

Deliberately absent: absolute advantage, "each country does what it is best
at", any welfare aggregation. Ricardo's chapter needs none of them.
-/

public section

namespace Ricardo

/-- **The 1817 reallocation.** Country 1 (England) shifts `δ` labour out of
wine into cloth; country 2 (Portugal) shifts `δ · a₂C / a₁C` out of cloth into
wine. World cloth output is exactly unchanged; world wine output strictly
rises. All of the economic content sits in `h_ca`, the comparative-advantage
ordering.

Read it for what it is: a marginal transformation identity plus a strict
inequality on the wine delta. It imposes no feasibility constraint on `δ` — a
real reallocation cannot draw more labour from a sector than that sector has —
and it asserts no welfare improvement. Call it a per-unit-of-reallocation
accounting identity under `h_ca`. -/
theorem labourSaving {a₁C a₁W a₂C a₂W : ℝ}
    (h₁C : 0 < a₁C) (h₁W : 0 < a₁W) (h₂C : 0 < a₂C) (h₂W : 0 < a₂W)
    (h_ca : a₁C * a₂W < a₂C * a₁W)
    (δ : ℝ) (hδ : 0 < δ) :
    δ / a₁C - (δ * a₂C / a₁C) / a₂C = 0 ∧
    0 < -δ / a₁W + (δ * a₂C / a₁C) / a₂W := by
  refine ⟨by field_simp [h₁C.ne', h₂C.ne']; ring, ?_⟩
  have key : 0 < δ * (a₂C * a₁W - a₁C * a₂W) :=
    mul_pos hδ (by linarith)
  field_simp [h₁C.ne', h₁W.ne', h₂C.ne', h₂W.ne']
  nlinarith

/-- England's side of the interval. Holding `Q` units of cloth from full
specialization, exporting `x`, importing `t · x` wine. The resulting bundle
cannot be produced at home with the labour that produced `Q`, provided the
terms of trade `t` (wine per unit of cloth) beat England's autarky cost ratio
`a₁C / a₁W`.

Note what is *not* a premise: `Q` need only be the reference labour bundle, and
`x ≤ Q` (not exporting more cloth than exists) is a modelling constraint that
this inequality never uses. -/
theorem england_bundle_unattainable {a₁C a₁W : ℝ} (h₁W : 0 < a₁W)
    (Q x t : ℝ) (hx : 0 < x)
    (ht : a₁C / a₁W < t) :
    ¬ (a₁C * (Q - x) + a₁W * (t * x) ≤ a₁C * Q) := by
  intro h
  have h1 : a₁C < a₁W * t := by
    have := ht
    field_simp at this ⊢
    nlinarith
  have h2 : a₁W * t ≤ a₁C :=
    le_of_mul_le_mul_right (by nlinarith [h]) hx
  linarith

/-- Portugal's side. Holding `R` units of wine, exporting `t · z` of them to
import `z` cloth. Unattainable at home whenever `t` is below Portugal's autarky
cost ratio `a₂C / a₂W`. -/
theorem portugal_bundle_unattainable {a₂C a₂W : ℝ} (h₂W : 0 < a₂W)
    (R z t : ℝ) (hz : 0 < z)
    (ht : t < a₂C / a₂W) :
    ¬ (a₂C * z + a₂W * (R - t * z) ≤ a₂W * R) := by
  intro h
  have h1 : a₂W * t < a₂C := by
    have := ht
    field_simp at this ⊢
    nlinarith
  have h2 : a₂C ≤ a₂W * t :=
    le_of_mul_le_mul_right (by nlinarith [h]) hz
  linarith

/-- The mutual-gain interval is nonempty, and its nonemptiness *is* comparative
advantage: `h_ca` is exactly its cross-multiplied form. -/
theorem interval_nonempty {a₁C a₁W a₂C a₂W : ℝ}
    (h₁W : 0 < a₁W) (h₂W : 0 < a₂W)
    (h_ca : a₁C * a₂W < a₂C * a₁W) :
    a₁C / a₁W < a₂C / a₂W := by
  field_simp
  nlinarith

/-- **Mutual gain.** Any terms of trade strictly between the two autarky cost
ratios leaves both countries holding bundles they could not have produced at
home with the same labour. -/
theorem mutualUnattainability {a₁C a₁W a₂C a₂W : ℝ}
    (h₁W : 0 < a₁W) (h₂W : 0 < a₂W)
    (Q R x z t : ℝ) (hx : 0 < x) (hz : 0 < z)
    (ht₁ : a₁C / a₁W < t) (ht₂ : t < a₂C / a₂W) :
    ¬ (a₁C * (Q - x) + a₁W * (t * x) ≤ a₁C * Q) ∧
    ¬ (a₂C * z + a₂W * (R - t * z) ≤ a₂W * R) :=
  ⟨england_bundle_unattainable h₁W Q x t hx ht₁, portugal_bundle_unattainable h₂W R z t hz ht₂⟩

/-!
## Ricardo's table, ch. VII

"England may be so circumstanced, that to produce the cloth may require the
labour of 100 men for one year; and if she attempted to make the wine, it might
require the labour of 120 men for the same time."

"To produce the wine in Portugal, might require only the labour of 80 men for
one year, and to produce the cloth in the same country, might require the
labour of 90 men for the same time."
-/

/-- Ricardo's coefficients satisfy the comparative-advantage ordering: England's
cloth is relatively cheaper (100 · 80 = 8000 against 90 · 120 = 10800). -/
theorem ricardo_ca : (100 : ℝ) * 80 < 90 * 120 := by norm_num

/-- Autarky cost of one unit of cloth in units of wine: England 5/6, Portugal
9/8. -/
example : (100 : ℝ) / 120 = (5 : ℝ) / 6 := by norm_num
example : (90 : ℝ) / 80 = (9 : ℝ) / 8 := by norm_num

/-- "Thus England would give the produce of the labour of 100 men, for the
produce of the labour of 80": the 1-for-1 exchange lies strictly inside the
mutual-gain interval (5/6, 9/8). -/
theorem ricardo_one_for_one_inside :
    (100 : ℝ) / 120 < (1 : ℝ) ∧ (1 : ℝ) < (90 : ℝ) / 80 := by norm_num

/-- The chapter's conclusion, machine-checked on the 1817 coefficients under a
1-for-1 exchange: neither country could have obtained these bundles at home. -/
theorem ricardo_traded_bundles_unattainable (Q R x z : ℝ) (hx : 0 < x) (hz : 0 < z) :
    ¬ ((100 : ℝ) * (Q - x) + 120 * (1 * x) ≤ 100 * Q) ∧
    ¬ ((90 : ℝ) * z + 80 * (R - 1 * z) ≤ 80 * R) :=
  mutualUnattainability (by norm_num) (by norm_num) Q R x z 1 hx hz (by norm_num) (by norm_num)

/-- The reallocation on Ricardo's own coefficients: England moves 10 man-years
out of wine into cloth, Portugal moves 9 man-years out of cloth into wine.
World cloth is unchanged (0.1 units each way); world wine rises by 7/240 of a
unit. -/
theorem ricardo_reallocation :
    (10 : ℝ) / 100 - (10 * 90 / 100) / 90 = 0 ∧
    0 < -(10 : ℝ) / 120 + (10 * 90 / 100) / 80 := by
  refine ⟨by norm_num, ?_⟩
  norm_num

/-- Negative control, and the honest one. Reverse the technology (England needs
120 for cloth, 100 for wine) and keep the same 1-for-1 exchange: the traded
bundle is now plainly attainable at home, because England's autarky cost ratio
6/5 no longer sits below the terms of trade. So the hypothesis in
`england_bundle_unattainable` is load-bearing, and the main theorem is not quietly true
for every input. -/
theorem reversed_tech_trade_attainable (Q x : ℝ) (hx : 0 ≤ x) :
    (120 : ℝ) * (Q - x) + 100 * (1 * x) ≤ 120 * Q := by linarith

/-- The same fact in ratio form: the strict-gain premise simply fails here. -/
theorem reversed_tech_ratio_fails : ¬ ((120 : ℝ) / 100 < (1 : ℝ)) := by norm_num

#print axioms labourSaving
#print axioms england_bundle_unattainable
#print axioms portugal_bundle_unattainable
#print axioms interval_nonempty
#print axioms mutualUnattainability
#print axioms ricardo_ca
#print axioms ricardo_one_for_one_inside
#print axioms ricardo_traded_bundles_unattainable
#print axioms ricardo_reallocation
#print axioms reversed_tech_trade_attainable
#print axioms reversed_tech_ratio_fails

end Ricardo
