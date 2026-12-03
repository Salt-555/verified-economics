/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module

public import Mathlib

public section

/-!
# Reswitching of production methods

Reswitching: the same method of production is cost-minimising at two separated
rates of interest, while a different method is cost-minimising in between.
Standard wording (Harcourt, *Capital-Reversing and Reswitching*): "the same
technique, having been the most profitable one for a particular set of values or
ranges of values of `r` and the wage rate (`w`), could also be the most profitable
at another range ... even though other techniques were the most profitable at
values of `r` and `w` in between."

## The model (dated labour, compound interest)

One commodity (corn) can be produced by two alternative methods. A method is
specified by how much labour is paid at the beginning of each of three periods;
wages are advanced and compounded at the interest factor `R = 1 + r`. With the
wage rate normalised to 1 ("labour commanded"), the unit cost of a method
`(a₁, a₂, a₃)` is eq. (5) of Fratini (2018):

    p(R) = a₁ R + a₂ R² + a₃ R³

This is the deliberate choice of setting. It is the *simplest* environment in
which reswitching is published, and because there is no inter-industry input the
whole admissibility apparatus (Perron roots, positivity of a price vector over a
range) is absent: `R ≥ 1` is the only side condition. A three-good
circulating-capital example, where that apparatus is load-bearing, is kept for a
later file.

## The exhibit

Method A: `a₁ = 2, a₂ = 7, a₃ = 1`. Method B: `b₁ = 8, b₂ = 2, b₃ = 2`. These are
the coefficients of Fratini (2018), MPRA Paper 87306, footnote 6, which attributes
similar examples to Samuelson (1966, p. 569) and Harcourt (1972, pp. 151-52).
Fratini's eq. (11) gives the cost difference as
`p a - p b = R [(a₁-b₁) + (a₂-b₂) R + (a₃-b₃) R²]`; for these numbers the bracket
is `-6 + 5R - R² = -(R-2)(R-3)`, so the switch points are exactly `R = 2` and
`R = 3`, i.e. rates of interest 100% and 200%. Everything here is exact rational
arithmetic: no decimals, no root-finding, no plotting.

## References (all opened during verification, 2026-12-02)

* S. M. Fratini, "A note on re-switching and the neo-Austrian concept of the
  average period of production", MPRA Paper 87306, June 2018. Equations (5), (6),
  (11); section 4; footnote 6. Open access: mpra.ub.uni-muenchen.de/87306/.
* P. A. Samuelson, "A Summing Up", QJE 80(4), 1966, p. 569 (paywalled; the
  coefficients above are the open-access reproduction in Fratini).
* G. C. Harcourt, *Cambridge Controversies in the Theory of Capital*, 1972,
  pp. 151-52 (not opened here).

Nothing below depends on a claim I could not open. The attribution chain for the
numbers runs through Fratini's footnote 6, which is opened text.
-/

namespace Reswitching

/-- Unit cost of one unit of corn for a method that advances `a₁`, `a₂`, `a₃`
units of labour at dates `t`, `t-1`, `t-2`, with wage rate 1 and compound interest
at interest factor `R`. Fratini (2018) eq. (5). -/
def unitCost (a₁ a₂ a₃ R : ℝ) : ℝ := a₁ * R + a₂ * R ^ 2 + a₃ * R ^ 3

/-- Method A: 2 units of labour at date `t`, 7 at `t-1`, 1 at `t-2`. -/
abbrev pA (R : ℝ) : ℝ := unitCost 2 7 1 R

/-- Method B: 8 units of labour at date `t`, 2 at `t-1`, 2 at `t-2`. -/
abbrev pB (R : ℝ) : ℝ := unitCost 8 2 2 R

/-- Cost difference in factored form: Fratini's eq. (11) at his footnote-6
coefficients, `R * (-6 + 5R - R²)`. -/
theorem costDiff_factorises (R : ℝ) :
    pA R - pB R = -(R * ((R - 2) * (R - 3))) := by
  show unitCost 2 7 1 R - unitCost 8 2 2 R = -(R * ((R - 2) * (R - 3)))
  unfold unitCost
  ring

/-- At zero interest the cheaper method is the one embodying less labour:
`pA 1 = 2+7+1 = 10 < 12 = 8+2+2 = pB 1`. This is why A is the method in use at
first, and it is the reason Fratini assumes `a₁+a₂+a₃ < b₁+b₂+b₃`. -/
theorem A_cheaper_at_zero_interest : pA 1 < pB 1 := by
  show (2 : ℝ) * 1 + 7 * 1 ^ 2 + 1 * 1 ^ 3 < 8 * 1 + 2 * 1 ^ 2 + 2 * 1 ^ 3
  norm_num

/-- Below the first switch point A is strictly cheaper. Every factor below is
positive, so the sign is a product of positives rather than a case split. -/
theorem A_cheaper_below_first_switch (R : ℝ) (hR : (1 : ℝ) ≤ R) (h : R < 2) :
    pA R < pB R := by
  have key : pB R - pA R = R * (2 - R) * (3 - R) := by
    show unitCost 8 2 2 R - unitCost 2 7 1 R = R * (2 - R) * (3 - R)
    unfold unitCost
    ring
  have h₁ : 0 < R := by linarith
  have h₂ : 0 < 2 - R := by linarith
  have h₃ : 0 < 3 - R := by linarith
  have hpos : 0 < R * (2 - R) * (3 - R) := mul_pos (mul_pos h₁ h₂) h₃
  linarith

/-- Between the two switch points B is strictly cheaper. -/
theorem B_cheaper_between_switches (R : ℝ) (h₂ : (2 : ℝ) < R) (h₃ : R < 3) :
    pB R < pA R := by
  have key : pA R - pB R = R * (R - 2) * (3 - R) := by
    show unitCost 2 7 1 R - unitCost 8 2 2 R = R * (R - 2) * (3 - R)
    unfold unitCost
    ring
  have h₁ : 0 < R := by linarith
  have h₂' : 0 < R - 2 := by linarith
  have h₃' : 0 < 3 - R := by linarith
  have hpos : 0 < R * (R - 2) * (3 - R) := mul_pos (mul_pos h₁ h₂') h₃'
  linarith

/-- Above the second switch point A is strictly cheaper again: this is the
"switch back". -/
theorem A_cheaper_above_second_switch (R : ℝ) (h : (3 : ℝ) < R) : pA R < pB R := by
  have key : pB R - pA R = R * (R - 2) * (R - 3) := by
    show unitCost 8 2 2 R - unitCost 2 7 1 R = R * (R - 2) * (R - 3)
    unfold unitCost
    ring
  have h₁ : 0 < R := by linarith
  have h₂ : 0 < R - 2 := by linarith
  have h₃ : 0 < R - 3 := by linarith
  have hpos : 0 < R * (R - 2) * (R - 3) := mul_pos (mul_pos h₁ h₂) h₃
  linarith

/-- **Reswitching.** A is cost-minimising at `R = 3/2` (interest 50%) and again at
`R = 4` (interest 300%), while B is cost-minimising strictly in between at
`R = 5/2` (interest 150%). Numbers: `pA` is `177/8` vs `pB` `93/4`; then `pA`
`515/8` vs `pB` `255/4`; then `pA` `184` vs `pB` `192`. -/
theorem reswitching :
    pA (3 / 2) < pB (3 / 2) ∧ pB (5 / 2) < pA (5 / 2) ∧ pA 4 < pB 4 := by
  refine ⟨?_, ?_, ?_⟩
  · show (2 : ℝ) * (3 / 2) + 7 * (3 / 2) ^ 2 + 1 * (3 / 2) ^ 3 <
      8 * (3 / 2) + 2 * (3 / 2) ^ 2 + 2 * (3 / 2) ^ 3
    norm_num
  · show (8 : ℝ) * (5 / 2) + 2 * (5 / 2) ^ 2 + 2 * (5 / 2) ^ 3 <
      2 * (5 / 2) + 7 * (5 / 2) ^ 2 + 1 * (5 / 2) ^ 3
    norm_num
  · show (2 : ℝ) * 4 + 7 * 4 ^ 2 + 1 * 4 ^ 3 < 8 * 4 + 2 * 4 ^ 2 + 2 * 4 ^ 3
    norm_num

/-- **Exactly two switch points.** At or above `R = 1` the two methods cost the
same if and only if `R = 2` or `R = 3`. So the phenomenon is not an artefact of
where one happens to sample: there are two crossings and they are these. -/
theorem switch_iff (R : ℝ) (hR : (1 : ℝ) ≤ R) : pA R = pB R ↔ R = 2 ∨ R = 3 := by
  constructor
  · intro h
    have key := costDiff_factorises R
    have hd : pA R - pB R = 0 := sub_eq_zero.mpr h
    rw [key] at hd
    rw [neg_eq_zero] at hd
    rcases mul_eq_zero.mp hd with hR₀ | hprod
    · exact absurd hR₀ (by linarith)
    · rcases mul_eq_zero.mp hprod with h₂ | h₃
      · exact Or.inl (sub_eq_zero.mp h₂)
      · exact Or.inr (sub_eq_zero.mp h₃)
  · rintro (rfl | rfl)
    · show (2 : ℝ) * 2 + 7 * 2 ^ 2 + 1 * 2 ^ 3 = 8 * 2 + 2 * 2 ^ 2 + 2 * 2 ^ 3
      norm_num
    · show (2 : ℝ) * 3 + 7 * 3 ^ 2 + 1 * 3 ^ 3 = 8 * 3 + 2 * 3 ^ 2 + 2 * 3 ^ 3
      norm_num

/-! ## The reversal of roundaboutness

Fratini's actual point is not just that the method in use comes back, but that the
neo-Austrian average period of production behaves paradoxically at the two switch
points: "in a neighbourhood of the first switching point R' ... we have Θ_a > Θ_b.
By contrast, in a neighbourhood of the second switching point R'', we have Θ_a <
Θ_b". The two orderings below are exactly that, at the two switch points, in
rational arithmetic. -/

/-- Cost-weighted average period of production ("duration") of a method at
interest factor `R`: each period's advanced cost is weighted by its own date,
divided by total advanced cost. -/
noncomputable def duration (a₁ a₂ a₃ R : ℝ) : ℝ :=
  (a₁ * R + 2 * (a₂ * R ^ 2) + 3 * (a₃ * R ^ 3)) / (a₁ * R + a₂ * R ^ 2 + a₃ * R ^ 3)

/-- At the first switch point (`R = 2`) A is the more roundabout method:
`duration A = 21/10 > 2 = duration B`. -/
theorem duration_first_switch : duration 2 7 1 2 > duration 8 2 2 2 := by
  unfold duration
  norm_num

/-- At the second switch point (`R = 3`) the ordering is reversed: A is now the
*less* roundabout method, `duration A = 71/32 < 37/16 = duration B`. Same two
methods, same dates, opposite ranking. -/
theorem duration_second_switch : duration 2 7 1 3 < duration 8 2 2 3 := by
  unfold duration
  norm_num

/-! ## Negative control: simple interest cannot do this

Fratini flags that under the linear (simple-interest) cost functions of his
eqs. (3)-(4) there is at most one switch, and that the reswitching result "is ...
bound up with the adoption of the simple interest formula". Proving the negation
formally is what makes the results above about *compound* interest rather than
about a lucky choice of coefficients. -/

/-- Unit cost under the *simple* interest formula: Fratini (2018) eq. (3). -/
def simpleCost (a₁ a₂ a₃ r : ℝ) : ℝ :=
  a₁ * (1 + r) + a₂ * (1 + 2 * r) + a₃ * (1 + 3 * r)

/-- An affine function of the rate of interest cannot be negative at two rates and
positive strictly between them. No side condition on the rates is needed: this is
global, which is the whole difference between a line and a cubic. -/
theorem affine_one_crossing_only (c₀ c₁ r₁ r₂ r₃ : ℝ)
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hneg₁ : c₀ + c₁ * r₁ < 0) (hneg₃ : c₀ + c₁ * r₃ < 0) (hpos₂ : 0 < c₀ + c₁ * r₂) :
    False := by
  rcases lt_trichotomy c₁ 0 with hc | hc | hc
  · -- c₁ < 0: the affine function is decreasing, so r₁ < r₂ puts it *higher* at r₂
    have k₁ : c₁ * r₂ < c₁ * r₁ := by nlinarith
    nlinarith
  · -- c₁ = 0: constant, cannot be negative and positive
    subst hc
    linarith
  · -- c₁ > 0: increasing, so r₂ < r₃ puts it higher at r₃ than at r₂
    have k₂ : c₁ * r₂ < c₁ * r₃ := by nlinarith
    nlinarith

/-- **No reswitching under simple interest.** Two methods with the same three
dated labour inputs, priced by the simple-interest formula: it is impossible for
one to be cheaper at two rates of interest while the other is cheaper between
them. Contrast `reswitching` above, where the same coefficients do exactly that
under compound interest. -/
theorem no_reswitching_under_simple_interest
    (a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ : ℝ)
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hA : simpleCost a₁ a₂ a₃ r₁ < simpleCost b₁ b₂ b₃ r₁)
    (hB : simpleCost b₁ b₂ b₃ r₂ < simpleCost a₁ a₂ a₃ r₂)
    (hA' : simpleCost a₁ a₂ a₃ r₃ < simpleCost b₁ b₂ b₃ r₃) : False := by
  have key : ∀ r : ℝ, simpleCost a₁ a₂ a₃ r - simpleCost b₁ b₂ b₃ r =
      (a₁ + a₂ + a₃ - b₁ - b₂ - b₃) + (a₁ + 2 * a₂ + 3 * a₃ - b₁ - 2 * b₂ - 3 * b₃) * r := by
    intro r
    unfold simpleCost
    ring
  have hneg₁ : (a₁ + a₂ + a₃ - b₁ - b₂ - b₃) +
      (a₁ + 2 * a₂ + 3 * a₃ - b₁ - 2 * b₂ - 3 * b₃) * r₁ < 0 := by
    rw [← key]; exact sub_lt_zero.mpr hA
  have hpos₂ : 0 < (a₁ + a₂ + a₃ - b₁ - b₂ - b₃) +
      (a₁ + 2 * a₂ + 3 * a₃ - b₁ - 2 * b₂ - 3 * b₃) * r₂ := by
    rw [← key]; exact sub_pos.mpr hB
  have hneg₃ : (a₁ + a₂ + a₃ - b₁ - b₂ - b₃) +
      (a₁ + 2 * a₂ + 3 * a₃ - b₁ - 2 * b₂ - 3 * b₃) * r₃ < 0 := by
    rw [← key]; exact sub_lt_zero.mpr hA'
  exact affine_one_crossing_only _ _ _ _ _ h₁₂ h₂₃ hneg₁ hneg₃ hpos₂

#print axioms costDiff_factorises
#print axioms A_cheaper_at_zero_interest
#print axioms A_cheaper_below_first_switch
#print axioms B_cheaper_between_switches
#print axioms A_cheaper_above_second_switch
#print axioms reswitching
#print axioms switch_iff
#print axioms duration_first_switch
#print axioms duration_second_switch
#print axioms affine_one_crossing_only
#print axioms no_reswitching_under_simple_interest

end Reswitching
