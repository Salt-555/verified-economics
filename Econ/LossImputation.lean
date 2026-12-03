/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

public section

namespace Econ.LossImputation

open BigOperators Finset

/-!
# Counting the same surplus three times: Wieser's arithmetic against Menger

Source, verbatim (Friedrich von Wieser, *Natural Value*, tr. C. G. Commons, 1893; opened by me in
`~/.hermes/cache/scratch/menger/wieser_nv_ucsb.txt`, acquisition recorded in `docs/citations.md` §5).
Book III ch. iv, printed pp. 83–85:

> Suppose three productive elements, employed in the most rational plan of production possible,
> promise in combination a product whose value amounts to 10 units of value. … Say that, by being
> each separately employed in some other group, the return of each of these three groups is raised
> by 3 units, and the three elements accordingly now produce a return amounting to 9 units of value.
> How in this case will the value of each single item be reckoned according to Menger's principle? By
> the decrease in return which ensues in the case of loss. In this case the decrease amounts to 10
> units — the full return of the best combination now broken up — of which, however, 6 can be
> recovered by the new employment of the two remaining elements. **The loss, therefore, amounts
> finally to 4, and this is true indifferently of any of the three goods. 12, then, is the value of
> the three taken together. But this is impossible, since, when most profitably employed, they can
> give only a return of 10.**

and the footnote on p. 85:

> Menger reckons this undivided residue to each separate factor instead of charging it to the entire
> amount, and thus the value comes out too high. In our example the surplus equals 1 (10-9). Menger
> calculates it three times instead of only once; **thus calculating two units too many, and showing
> a value of 12 where there is only a return of 10.**

and, on the same page, the diagnosis:

> The deciding element is not that portion of the return which is lost through the loss of a good,
> but that which is secured by its possession.

## What is proved

`lossImputation_excess_eq_pred_mul_surplus` is the footnote as algebra: the total that
loss-imputation produces exceeds the best return by exactly **(n − 1) times the undivided surplus**
— so for Wieser's three elements it is two copies of a surplus of 1, which is his "two units too
many." `lossImputation_exact_iff` settles when the procedure is right: **iff there is one element or
no surplus**. `lossImputation_exceeds_return` is the refutation proper. And
`less_fallback_higher_valuation` formalizes his separate complaint on p. 84, that on Menger's
principle "the higher valuation would be that of the person who had the least to fall back upon":
the reckoning is strictly decreasing in what the elements earn elsewhere, so a better outside
option makes a productive possession look *worth less*.

## Faithfulness: what this file does NOT claim

* **It formalizes Wieser's report of Menger's method, not Menger's text.** Whether Carl Menger's
  *Principles* really reckons the undivided residue to each factor is a separate question about a
  different book, not settled here. The theorems are about the procedure as the passage above
  describes it. Every name in this file is deliberately neutral about whose method it is.
* **Wieser's remedy is not formalized.** His positive procedure — value by "what is secured by its
  possession" rather than by loss — is quoted above but not encoded, because this passage does not
  give an algorithm for it. Nothing here proves Wieser's own account correct.
* **No name collision is being ridden.** The library survey (`docs/citations.md` §6b) records three
  neighbours this file is *not*: `atlas-lean`'s `ProductExhaustion` (the Euler/Wicksteed identity for
  a differentiable constant-returns product), `atlas-lean`'s `InputOutput/` Leontief quantity system,
  and `praxeology-lean`'s `ordinal_backward_value_imputation` (a single-agent ordinal fact about one
  unit). This file has no production function, no input-output matrix and no ordinal marginal unit:
  it is finite sums over a list of outside-options and one arithmetic identity.
* Elements are individually re-employable at a stated outside value, and the best combination is
  the one actually chosen. Böhm-Bawerk's "substitution value" (discussed in Wieser's own second
  footnote, lines 5668–5697) is adjacent and is not modelled.
* **Wieser's numbers are Wieser's**, not ours: 3 elements, 10, 3 each. Unlike most files here, the
  witnesses in the `wieser_` theorems are transcribed from the text.
-/

/-- **Loss-imputation, as described in the passage above.** `n` complementary elements are together
in their best combination, which returns `R`. Element `j` could instead be re-employed elsewhere for
`w j`. Losing element `i` breaks the combination (costing `R`) and leaves the other `n − 1` elements
to earn their outside values. -/
def elementLoss (n : ℕ) (R : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  R - ∑ j ∈ Finset.univ.erase i, w j

/-- The value the whole set comes to when each element is reckoned at its own loss. -/
def lossImputationTotal (n : ℕ) (R : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, elementLoss n R w i

/-- The outside return of all `n` elements, minus what one of them earns. -/
theorem sum_erase_eq_total_sub (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, w j = ∑ j : Fin n, w j - w i := by
  have h := sum_erase_add (s := Finset.univ) (f := w) (a := i) (Finset.mem_univ i)
  linarith

/-- **The accounting identity behind Wieser's example.** Summing each element's loss gives `nR` less
`(n − 1)` copies of the outside total: every element's re-employment is counted in `n − 1` different
losses. For 3 elements at 10 with outside options summing to 9 this is 30 − 18 = 12. -/
theorem lossImputationTotal_eq (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w = (n : ℝ) * R - ((n : ℝ) - 1) * ∑ j : Fin n, w j := by
  have key : ∀ i : Fin n, elementLoss n R w i = R - ∑ j : Fin n, w j + w i := by
    intro i
    rw [elementLoss, sum_erase_eq_total_sub]
    ring
  unfold lossImputationTotal
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Wieser's footnote as algebra: the excess is (n − 1) copies of the surplus.** The undivided
surplus is `R - ∑ w`; the reckoning counts it once for each element beyond the first. His example has
surplus 1 and n = 3, hence "two units too many". -/
theorem lossImputation_excess_eq_pred_mul_surplus (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w - R = ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j) := by
  rw [lossImputationTotal_eq]
  ring

/-- **The refutation proper.** With more than one element and a positive surplus, reckoning each
element by its own loss values the set above the best return it could ever give. -/
theorem lossImputation_exceeds_return (n : ℕ) (R : ℝ) (w : Fin n → ℝ)
    (hn : 2 ≤ n) (hR : ∑ j : Fin n, w j < R) : R < lossImputationTotal n R w := by
  have hpos : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  rw [← sub_pos, lossImputation_excess_eq_pred_mul_surplus]
  exact mul_pos (by linarith) (sub_pos.mpr hR)

/-- **Exactly when the procedure is right:** one element, or no surplus to divide. This is the
sharpest thing the example supports — Menger's reckoning is not merely large, it is exact under a
condition one can check. -/
theorem lossImputation_exact_iff (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w = R ↔ (n = 1 ∨ R = ∑ j : Fin n, w j) := by
  rw [lossImputationTotal_eq, ← sub_eq_zero]
  have h : (n : ℝ) * R - ((n : ℝ) - 1) * ∑ j : Fin n, w j - R
      = ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j) := by ring
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨fun e => e.imp ?_ id, fun e => e.imp ?_ id⟩
  · intro hh; exact_mod_cast hh
  · intro hh; exact_mod_cast hh

/-- **Wieser's separate complaint on p. 84.** Two holders with the same best combination but
different outside options: the one with *more* to fall back on is valued *lower* by the loss
reckoning. In his words, on Menger's principle "the higher valuation would be that of the person who
had the least to fall back upon," which he takes as a reductio. -/
theorem less_fallback_higher_valuation (n : ℕ) (R : ℝ) (w₁ w₂ : Fin n → ℝ)
    (hn : 2 ≤ n) (h : ∑ j : Fin n, w₂ j < ∑ j : Fin n, w₁ j) :
    lossImputationTotal n R w₁ < lossImputationTotal n R w₂ := by
  have hpos : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hd : lossImputationTotal n R w₂ - lossImputationTotal n R w₁
      = ((n : ℝ) - 1) * (∑ j : Fin n, w₁ j - ∑ j : Fin n, w₂ j) := by
    rw [lossImputationTotal_eq, lossImputationTotal_eq]
    ring
  rw [← sub_pos, hd]
  exact mul_pos (by linarith) (by linarith)

/-! ## Wieser's example, in his numbers -/

/-- Three elements, each re-employable elsewhere for 3 units. Wieser's stipulation, not ours. -/
def wieserOutside : Fin 3 → ℝ := fun _ => 3

/-- "the three elements accordingly now produce a return amounting to 9 units of value" -/
theorem wieser_outside_return : ∑ j : Fin 3, wieserOutside j = 9 := by
  simp [wieserOutside, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- "The loss, therefore, amounts finally to 4, and this is true indifferently of any of the three
goods" — 10 for the broken combination, less 6 recoverable by the other two. -/
theorem wieser_loss_per_element (i : Fin 3) : elementLoss 3 10 wieserOutside i = 4 := by
  rw [elementLoss, sum_erase_eq_total_sub, wieser_outside_return]
  have hsum : ∑ j : Fin 3, wieserOutside j = 9 := wieser_outside_return
  have hi : wieserOutside i = 3 := rfl
  linarith

/-- "12, then, is the value of the three taken together." -/
theorem wieser_total_is_twelve : lossImputationTotal 3 10 wieserOutside = 12 := by
  rw [lossImputationTotal_eq, wieser_outside_return]
  norm_num

/-- "thus calculating two units too many" — and the surplus being counted is 1 = 10 − 9. -/
theorem wieser_excess_is_two : lossImputationTotal 3 10 wieserOutside - 10 = 2 := by
  rw [lossImputation_excess_eq_pred_mul_surplus, wieser_outside_return]
  norm_num

/-! ## Audit -/

#print axioms sum_erase_eq_total_sub
#print axioms lossImputationTotal_eq
#print axioms lossImputation_excess_eq_pred_mul_surplus
#print axioms lossImputation_exceeds_return
#print axioms lossImputation_exact_iff
#print axioms less_fallback_higher_valuation
#print axioms wieser_outside_return
#print axioms wieser_loss_per_element
#print axioms wieser_total_is_twelve
#print axioms wieser_excess_is_two

end Econ.LossImputation
