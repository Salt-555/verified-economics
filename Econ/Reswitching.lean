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
rates of interest, while a different method is cost-minimising in between. The
wider definition quoted in the literature (Harcourt, "Capital-Reversing and
Reswitching", in *The Making of a Post-Keynesian Economist: Cambridge Harvest*,
Palgrave 2012, ch. 5, DOI 10.1057/9780230348653_5) speaks of a technique being
"the most profitable one" at two separated ranges of `r` *and* the wage rate `w`.
What this file proves is the one-parameter statement at a fixed wage: a method has
lower unit cost at two separated interest factors. That is the source's own
operative criterion ("A is therefore the cost-minimising method at first ... B
becomes the cost-minimising method"), and the gap between the two wordings is
recorded here rather than papered over.

## The model (dated labour, compound interest)

One commodity (corn) can be produced by two alternative methods. A method is
specified by how much labour is paid at the beginning of each of three periods;
wages are advanced and compounded at the interest factor `R = 1 + r`. With the
wage rate normalised to 1 ("labour commanded"), the unit cost of a method
`(a₁, a₂, a₃)` is eq. (5) of Fratini (2018):

    p(R) = a₁ R + a₂ R² + a₃ R³

This is a deliberately minimal environment: one consumption good, dated primary
labour only, no produced means of production. The consequences are worth stating
plainly. With no inter-industry input, the admissibility apparatus a
circulating-capital model needs (Perron roots, positivity of a price vector over a
range) is absent, and `R ≥ 1` is the only side condition. `unitCost` is linear in the
labour coefficients, so scaling it by a positive wage preserves every cost ordering
(`switch_points_independent_of_wage`); that is a fact about the ordering on ℝ and
does not by itself establish anything about wage normalisation, since this model
contains no wage variable to normalise. For the same reason this
model cannot exhibit a wage-profit frontier, aggregate capital reversing, or any
refutation of an aggregate production function. It is a reswitching exhibit, not
the whole controversy. A three-good circulating-capital example, where that
apparatus is load-bearing, is kept for a later file.

## The exhibit

Method A: `a₁ = 2, a₂ = 7, a₃ = 1`. Method B: `b₁ = 8, b₂ = 2, b₃ = 2`. These are
the numbers Fratini prints in MPRA Paper 87306, footnote 6, where he writes only
that "similar examples can be found, for instance, in Samuelson (1966, p. 569) and
Harcourt (1972, pp. 151-52)" — not that these six numbers are Samuelson's, so
nothing below rests on that.

Fratini's eq. (11) gives the cost difference as
`p a - p b = R [(a₁-b₁) + (a₂-b₂) R + (a₃-b₃) R²]`. For these numbers the bracket
is `-6 + 5R - R² = -(R-2)(R-3)`. **The values `R = 2` and `R = 3` are computed here
from his coefficients; the paper itself says only that there are "up to two"
switching points, and labels them `R'`, `R''` as unvalued marks on the axis of its
fig. 4.** Everything here is exact rational arithmetic: no decimals, no
root-finding, no values read off a figure.

## What is and is not formalized from the source

Formalized: eqs. (5), (6) as `unitCost`, eq. (3) as `simpleCost`, the eq. (11)
difference, the regime pattern with the switch-back, the exact switch set, the §4
general "up to two" bound (`at_most_two_switch_points`), and the cost-weighted
average period `Θ` at the two switch points. To be exact about the status of that
bound: it is the degree of a polynomial. Fratini's own sentence carries the reason
("as this expression is a second-degree polynomial, there can be up to two..."),
so formalizing it establishes nothing new mathematically; what the formalization
buys is that the bound is pinned to the exact hypotheses (methods distinct,
interest factors positive) instead of being waved at. Do not cite it as a
contribution.

Not formalized: the neighbourhood form of the `Θ` ordering (the theorems here are
at the switch points, which is weaker than "in a neighbourhood of"), and the
paper's headline paradox, that under reswitching the most roundabout method may
give the *smallest net output per worker* (his eqs. (12)-(13), `y_a = 1/10 >
y_b = 1/12`, proposition 3).

## References

* S. M. Fratini, "A note on re-switching and the neo-Austrian concept of the
  average period of production", MPRA Paper 87306, June 2018. Equations (3), (5),
  (6), (7), (11); section 4; footnote 6. Open access, opened 2026-12-02:
  mpra.ub.uni-muenchen.de/87306/.
* G. C. Harcourt, "Capital-Reversing and Reswitching", in *The Making of a
  Post-Keynesian Economist: Cambridge Harvest* (Palgrave, 2012), ch. 5,
  DOI 10.1057/9780230348653_5. Source of the definition quoted at the top; opened
  in the verification round that produced this file's annotations.
* P. A. Samuelson, "A Summing Up", QJE 80(4), 1966, pp. 568-583; Fratini cites a
  similar example at p. 569. Paywalled, not opened here.
* G. C. Harcourt, *Some Cambridge Controversies in the Theory of Capital*,
  Cambridge University Press, 1972, pp. 151-52. Cited by Fratini, whose own
  bibliography gives the title incompletely. Not opened here.

No theorem below depends on an unopened source; the last two entries are attribution
for the coefficients only.
-/

namespace Reswitching

/-- Unit cost of one unit of corn for a method that advances `a₁`, `a₂`, `a₃`
units of labour at dates `t`, `t-1`, `t-2`, with wage rate 1 and compound interest
at interest factor `R`. Fratini (2018) eq. (5). The labour dated `t` is paid at the
beginning of `t` and carries one period of interest; delivery is at the end of `t`. -/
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

/-- **Scaling by a positive wage preserves every cost ordering.** Restoring a wage
rate `w` multiplies both unit costs by `w`, so which method is cheaper — and hence
every switch point — is unchanged for every `w > 0`.

**Demoted 2026-12-02; read the scope.** The content is `mul_lt_mul_of_pos_left`: for
`0 < w`, `w * a < w * b ↔ a < b`. This model has no wage variable — wages are
normalised to 1 in the definition of `unitCost` — so this theorem cannot be evidence
about whether the *normalisation* discards anything. It says only that the ordering
this file reasons about is invariant under a positive scale factor, and it would
become a substantive claim only once produced means of production enter, since then
`w` enters the two cost functions non-proportionally. -/
theorem switch_points_independent_of_wage (w : ℝ) (hw : 0 < w) (R : ℝ) :
    w * pA R < w * pB R ↔ pA R < pB R := by
  constructor
  · intro h
    by_contra hn
    have hge : w * pA R ≥ w * pB R :=
      mul_le_mul_of_nonneg_left (not_lt.mp hn) hw.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left h hw

/-- At zero interest the cheaper method is the one embodying less labour:
`pA 1 = 2+7+1 = 10 < 12 = 8+2+2 = pB 1`. This is why A is the method in use at
first, and it is the reason Fratini assumes `a₁+a₂+a₃ < b₁+b₂+b₃`. -/
theorem A_cheaper_at_zero_interest : pA 1 < pB 1 := by
  show (2 : ℝ) * 1 + 7 * 1 ^ 2 + 1 * 1 ^ 3 < 8 * 1 + 2 * 1 ^ 2 + 2 * 1 ^ 3
  norm_num

/-- Below the first switch point A is strictly cheaper. Every factor below is
positive, so the sign is a product of positives rather than a case split. Covers
all of `[1, 2)`; the paper asserts the comparison only "for `R` close to 1". -/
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
same if and only if `R = 2` or `R = 3`. Derived here from the footnote-6
coefficients; the paper states only "up to two" and prints `R'`, `R''` as unvalued
axis marks. The hypothesis `1 ≤ R` is load-bearing, and matches the paper's own
"Now, since R ≥ 1": `R = 0` is a third root of `-(R(R-2)(R-3))` and is not a switch
point in any economic sense. -/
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

/-- Helper for the general bound (not private on purpose: a `private theorem` in a
namespace gets an unreadable `_private.Econ.Reswitching.N...` name in `#print axioms`).
A quadratic that is not identically zero cannot
vanish at three points without two of them coinciding. Subtracting pairs of the
three equations forces `c₂ = 0`, then `c₁ = 0`, then `c₀ = 0`. -/
theorem quad_not_three_roots (c₀ c₁ c₂ : ℝ)
    (hne : ¬(c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) (R₁ R₂ R₃ : ℝ)
    (h₁ : c₀ + c₁ * R₁ + c₂ * R₁ ^ 2 = 0)
    (h₂ : c₀ + c₁ * R₂ + c₂ * R₂ ^ 2 = 0)
    (h₃ : c₀ + c₁ * R₃ + c₂ * R₃ ^ 2 = 0) :
    R₁ = R₂ ∨ R₂ = R₃ ∨ R₁ = R₃ := by
  by_cases h₁₂ : R₁ = R₂
  · exact Or.inl h₁₂
  by_cases h₂₃ : R₂ = R₃
  · exact Or.inr (Or.inl h₂₃)
  by_cases h₁₃ : R₁ = R₃
  · exact Or.inr (Or.inr h₁₃)
  exfalso
  have s₁₂ : c₁ + c₂ * (R₁ + R₂) = 0 := by
    have d : (R₁ - R₂) * (c₁ + c₂ * (R₁ + R₂))
        = c₁ * (R₁ - R₂) + c₂ * (R₁ ^ 2 - R₂ ^ 2) := by ring
    have hz : (R₁ - R₂) * (c₁ + c₂ * (R₁ + R₂)) = 0 := by rw [d]; linarith
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h₁₂)
  have s₂₃ : c₁ + c₂ * (R₂ + R₃) = 0 := by
    have d : (R₂ - R₃) * (c₁ + c₂ * (R₂ + R₃))
        = c₁ * (R₂ - R₃) + c₂ * (R₂ ^ 2 - R₃ ^ 2) := by ring
    have hz : (R₂ - R₃) * (c₁ + c₂ * (R₂ + R₃)) = 0 := by rw [d]; linarith
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h₂₃)
  have hc₂ : c₂ = 0 := by
    have hz : c₂ * (R₁ - R₃) = 0 := by linarith
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h₁₃)
  have hc₁ : c₁ = 0 := by
    rw [hc₂] at s₁₂
    simpa using s₁₂
  have hc₀ : c₀ = 0 := by
    rw [hc₁, hc₂] at h₁
    simpa using h₁
  exact hne ⟨hc₀, hc₁, hc₂⟩

/-- **At most two switch points, for arbitrary methods.** Fratini §4: "as this
expression is a second-degree polynomial, there can be up to two different
interest-factor levels for which `p_a – p_b = 0`".

HONEST STATUS: the paper's sentence already contains the proof, because a nonzero
quadratic has at most two roots, and that is what `quad_not_three_roots` is. This
theorem is a restatement with the hypotheses made explicit — the two methods
distinct, the interest factors positive — for every pair of three-date methods
rather than the footnote-6 pair alone. It is a housekeeping result, not a new
mathematical fact, and it should never be described as having settled an
open question. `reswitching` above shows the bound 2 is attained. The
distinctness hypothesis is needed: if the two methods coincide, costs are equal
everywhere and every rate is a "switch point". -/
theorem at_most_two_switch_points (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hne : ¬(a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃))
    (R₁ R₂ R₃ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (h₁ : unitCost a₁ a₂ a₃ R₁ = unitCost b₁ b₂ b₃ R₁)
    (h₂ : unitCost a₁ a₂ a₃ R₂ = unitCost b₁ b₂ b₃ R₂)
    (h₃ : unitCost a₁ a₂ a₃ R₃ = unitCost b₁ b₂ b₃ R₃) :
    R₁ = R₂ ∨ R₂ = R₃ ∨ R₁ = R₃ := by
  have key : ∀ R : ℝ, unitCost a₁ a₂ a₃ R - unitCost b₁ b₂ b₃ R =
      R * ((a₁ - b₁) + (a₂ - b₂) * R + (a₃ - b₃) * R ^ 2) := by
    intro R
    unfold unitCost
    ring
  have hcne : ¬(a₁ - b₁ = 0 ∧ a₂ - b₂ = 0 ∧ a₃ - b₃ = 0) := by
    rintro ⟨e₁, e₂, e₃⟩
    exact hne ⟨sub_eq_zero.mp e₁, sub_eq_zero.mp e₂, sub_eq_zero.mp e₃⟩
  -- at a positive interest factor the common factor R drops out of the comparison
  have q₁ : (a₁ - b₁) + (a₂ - b₂) * R₁ + (a₃ - b₃) * R₁ ^ 2 = 0 := by
    have hz : R₁ * ((a₁ - b₁) + (a₂ - b₂) * R₁ + (a₃ - b₃) * R₁ ^ 2) = 0 := by
      rw [← key R₁, h₁, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hR₁)
  have q₂ : (a₁ - b₁) + (a₂ - b₂) * R₂ + (a₃ - b₃) * R₂ ^ 2 = 0 := by
    have hz : R₂ * ((a₁ - b₁) + (a₂ - b₂) * R₂ + (a₃ - b₃) * R₂ ^ 2) = 0 := by
      rw [← key R₂, h₂, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hR₂)
  have q₃ : (a₁ - b₁) + (a₂ - b₂) * R₃ + (a₃ - b₃) * R₃ ^ 2 = 0 := by
    have hz : R₃ * ((a₁ - b₁) + (a₂ - b₂) * R₃ + (a₃ - b₃) * R₃ ^ 2) = 0 := by
      rw [← key R₃, h₃, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (ne_of_gt hR₃)
  exact quad_not_three_roots (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) hcne R₁ R₂ R₃ q₁ q₂ q₃

/-! ## The reversal of roundaboutness

Fratini's own thesis is sharper than what is proved below, and the gap is worth
stating rather than hiding. He writes: "in a neighbourhood of the first switching
point R', the curve is increasing, and this means Θ_a > Θ_b. By contrast, in a
neighbourhood of the second switching point R'', we have Θ_a < Θ_b". The two
theorems below establish the strict inequalities **at** `R = 2` and `R = 3`, which
is weaker than an open-neighbourhood claim: the neighbourhood form additionally
needs where `Θ_a - Θ_b` changes sign (once, between 2 and 3) plus continuity, and
is not formalized here. His headline paradox — that under reswitching the most
roundabout method can give the smallest net output per worker — is not formalized
in this file at all. -/

/-- Cost-weighted average period of production ("duration") of a method at interest
factor `R`: each period's advanced cost weighted by its position in the three-period
sequence (weights 1, 2, 3), over total advanced cost. Fratini eq. (7); his eq. (9)
identifies the same quantity with the elasticity `(dp/dR)(R/p)`. -/
noncomputable def duration (a₁ a₂ a₃ R : ℝ) : ℝ :=
  (a₁ * R + 2 * (a₂ * R ^ 2) + 3 * (a₃ * R ^ 3)) / (a₁ * R + a₂ * R ^ 2 + a₃ * R ^ 3)

/-- At the first switch point (`R = 2`) A is the more roundabout method:
`duration A = 21/10 > 2 = duration B`. This is Fratini's R' ordering, at the point. -/
theorem duration_first_switch : duration 2 7 1 2 > duration 8 2 2 2 := by
  unfold duration
  norm_num

/-- At the second switch point (`R = 3`) the ordering is reversed: A is now the
*less* roundabout method, `duration A = 71/32 < 37/16 = duration B`. Same two
methods, same dates, opposite ranking. This confirms the sentence in which Fratini
says the same method can have the shortest average period at one switch point and
the longest at the other. -/
theorem duration_second_switch : duration 2 7 1 3 < duration 8 2 2 3 := by
  unfold duration
  norm_num

/-! ## Negative control: simple interest cannot do this

Fratini closes his section 2 with "This result is, however, bound up with the
adoption of the simple interest formula (assumption A.3). As we shall see in the
following sections, adoption of the compound interest formula instead leads to
different conclusions." "This result" there is the section-2 outcome: exactly one
switch at a single rate, with the incoming method the shorter-period one. So the
sentence anchors the *absence* of reswitching to simple interest; compound interest
is what buys the switch-back. Proving the negation formally is what makes the
results above about *compound* interest rather than about a lucky choice of
coefficients. The paper states no "at most one switch" theorem, so the theorem
below is a strengthening, not a quotation. -/

/-- Unit cost under the *simple* interest formula: Fratini (2018) eq. (3). -/
def simpleCost (a₁ a₂ a₃ r : ℝ) : ℝ :=
  a₁ * (1 + r) + a₂ * (1 + 2 * r) + a₃ * (1 + 3 * r)

/-- An affine function of the rate of interest cannot be negative at two rates and
positive strictly between them. No side condition on the rates is needed: this is
global, which is the whole difference between a line and a cubic. Stand-alone
lemma with no counterpart stated in the source. -/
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

/-- **No reswitching under simple interest.** Two methods with the same three-date
structure — but generally different labour coefficients — priced by the
simple-interest formula: it is impossible for one to be cheaper at two rates of
interest while the other is cheaper between them. The coefficients are arbitrary,
so this covers the very pair that reswitches under compound interest
(`reswitching` above). Read the two results together: the coefficients are not what
does the work, the compounding is. -/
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
#print axioms switch_points_independent_of_wage
#print axioms A_cheaper_at_zero_interest
#print axioms A_cheaper_below_first_switch
#print axioms B_cheaper_between_switches
#print axioms A_cheaper_above_second_switch
#print axioms reswitching
#print axioms switch_iff
#print axioms quad_not_three_roots
#print axioms at_most_two_switch_points
#print axioms duration_first_switch
#print axioms duration_second_switch
#print axioms affine_one_crossing_only
#print axioms no_reswitching_under_simple_interest

end Reswitching
