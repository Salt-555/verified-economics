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

`lossImputation_excess_eq_pred_mul_surplus` says the total that loss-imputation produces exceeds
the best return by exactly **(n − 1) times the undivided surplus**. His footnote states the one
instance — "Menger calculates it three times instead of only once" — and the n-general formula, like
`lossImputation_exact_iff`'s condition (**iff there is one element or no surplus**), is **our**
generalization of his single example, not a transcription of his claim: he never writes an n. What
the transcription covers is the arithmetic of his three elements: two copies of a surplus of 1, his
"two units too many." `lossImputation_exceeds_return` is the refutation proper.

`less_fallback_higher_valuation` is the half of his two-persons passage that is a theorem. What he
**asserts** (printed p. 84, lines 5628-5633) is an invariance: "Two persons who are both in exactly
the same circumstances, and whose judgment agrees as to the best arrangements for production, must
obviously ascribe precisely the same value to their productive possessions, although one of them
should have something better to fall back upon in case the first plan falls through." What he
**reports** of the method is that it breaks it: "the higher valuation would be that of the person who
had the least to fall back upon" (lines 5634-5638). The theorem is the reported half — the reckoning is strictly
decreasing in the outside options, so it cannot satisfy his invariance. The invariance itself is a
claim about value, and no theorem here states or refutes it.

`lossImputationTotalWithResidual` and its four results take up the assumption the refutation rests
on. `elementLoss` charges the entire return `R` to every breakage; `residual_exceeds_return_iff`
replaces that with a surviving share and says exactly when the reckoning still lands above the
return: when the survivors together are smaller than the `(n − 1)` surplus copies. On his own
numbers, one unit surviving each breakage is enough to turn 12 into 9, below the return of 10
(`wieser_residual_total_is_nine`, `wieser_residual_understates_return`) — so what this file refutes
is loss-imputation applied to combinations that really do break up completely, which is what his own
general sentence about complementarity says is rare. See below.

## Faithfulness: what this file does NOT claim

* **It formalizes Wieser's report of Menger's method, not Menger's text.** Whether Carl Menger's
  *Principles* really reckons the undivided residue to each factor is a separate question about a
  different book, not settled here. The theorems are about the procedure as the passage above
  describes it. Every name in this file is deliberately neutral about whose method it is.
* **Wieser's remedy is not formalized.** His positive procedure — value by "what is secured by its
  possession" rather than by loss — is quoted above but not encoded, because *this* passage does not
  say how to carry it out. He does write a procedure elsewhere: Book III ch. v supplies a literal
  system of simultaneous equations with a solution, and that one is formalized in
  `Econ/ImputationSystem.lean`. Nothing here proves Wieser's own account correct.
* **The block quotes above are transcribed with the scan's typographic errors silently repaired.**
  The OCR renders "Menger's" as "Monger's" at line 5584 and "Meuger's" at line 5664, and "units" as
  "u-nits" at line 5586. We corrected those three in the quotes and say so here rather than letting
  the reader think the scan reads smoothly.
* **No name collision is being ridden.** The library survey (`docs/citations.md` §6b) records three
  neighbours this file is *not*: `atlas-lean`'s `ProductExhaustion` (the Euler/Wicksteed identity for
  a differentiable constant-returns product), `atlas-lean`'s `InputOutput/` Leontief quantity system,
  and `praxeology-lean`'s `ordinal_backward_value_imputation` (a single-agent ordinal fact about one
  unit). This file has no production function, no input-output matrix and no ordinal marginal unit:
  it is finite sums over a list of outside-options and one arithmetic identity.
* **The worked example assumes total breakage; Wieser's general sentence does not.** Printed p. 82
  (lines 5543-5546): "Only a portion of the return from the combination ever depends upon any one
  single element of production; never (except in a few cases which scarcely require to be
  considered) the entire return." `elementLoss` is the exception he brackets, and the residual
  section above is what happens when the bracket is removed. His numbers are the exception's numbers.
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

/-- The outside return of all `n` elements, minus what one of them earns. This is
mathlib's `Finset.sum_erase_eq_sub` read at `s = Finset.univ`, and it is kept as a named
declaration only because two proofs below use that instance. An earlier version of this file's
fold-out claimed the lemma was absent from the pinned mathlib and that `sum_erase_add` was "the
nearest"; that was my grep's limitation, not the library's -- see `docs/citations.md` C21
correction. -/
theorem sum_erase_eq_total_sub (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, w j = ∑ j : Fin n, w j - w i :=
  Finset.sum_erase_eq_sub (Finset.mem_univ i)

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
sharpest thing the example supports — the reckoning is not merely large, it is exact under a
condition one can check. No `1 ≤ n` hypothesis appears, and none is needed: at `n = 0` both sides
reduce to `R = 0`, so the empty element-set is absorbed into the "no surplus" disjunct. That
instance is economically meaningless data rather than a false case, which is why the unconditional
form is stated. -/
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

/-- "In our example the surplus equals 1 (10-9)" — the quantity the method counts once per element.
Stated rather than left implicit, because it is the number the whole excess is a multiple of. -/
theorem wieser_surplus_is_one : (10 : ℝ) - ∑ j : Fin 3, wieserOutside j = 1 := by
  rw [wieser_outside_return]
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
/-! ## What the reckoning assumes about a broken combination -/

/-- **A partial breakage.** Wieser's own general description of complementarity, printed p. 82
(lines 5543-5546): "Only a portion of the return from the combination ever depends upon any one
single element of production; never (except in a few cases which scarcely require to be
considered) the entire return." `elementLoss` above encodes the case he calls rare: losing one
element destroys all of `R`. Here `rho i` is the part of the return that survives without element
`i`, so breaking the combination costs `R - rho i` instead of the whole `R`, and the reckoning has
less to charge. -/
def elementLossWithResidual (n : ℕ) (R : ℝ) (w : Fin n → ℝ) (rho : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  R - rho i - ∑ j ∈ Finset.univ.erase i, w j

/-- The value the set comes to when each element is reckoned at a loss that leaves a survivor's
share standing. -/
def lossImputationTotalWithResidual (n : ℕ) (R : ℝ) (w : Fin n → ℝ)
    (rho : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, elementLossWithResidual n R w rho i

/-- **The same accounting with survivors.** Each element's re-employment is still counted in
`n − 1` different losses; the surviving shares are then subtracted once each, because each
breakage leaves only its own `rho i` standing. -/
theorem lossImputationTotalWithResidual_eq (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    lossImputationTotalWithResidual n R w rho
      = (n : ℝ) * R - ((n : ℝ) - 1) * ∑ j : Fin n, w j - ∑ j : Fin n, rho j := by
  have key : ∀ i : Fin n, elementLossWithResidual n R w rho i
      = R - ∑ j : Fin n, w j + w i - rho i := by
    intro i
    rw [elementLossWithResidual, sum_erase_eq_total_sub]
    ring
  unfold lossImputationTotalWithResidual
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The reckoning of the section above is the zero-residual case.** Loss-imputation as this file
first defined it is `lossImputationTotalWithResidual` with `rho = 0`: the assumption that a broken
combination returns nothing by itself. -/
theorem lossImputationTotal_eq_zero_residual (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w = lossImputationTotalWithResidual n R w 0 := by
  rw [lossImputationTotal_eq, lossImputationTotalWithResidual_eq]
  simp only [Pi.zero_apply, Finset.sum_const_zero]
  ring

/-- **The excess with survivors: the same surplus copies, less what stays standing.** -/
theorem lossImputation_excess_with_residual (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    lossImputationTotalWithResidual n R w rho - R
      = ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j) - ∑ j : Fin n, rho j := by
  rw [lossImputationTotalWithResidual_eq]
  ring

/-- **How much survival kills the over-count.** The reckoning lands above the best return exactly
when the surviving shares together are smaller than the `(n − 1)` copies of the surplus that the
zero-residual reckoning counts twice. Wieser's refutation of the method is therefore a refutation
of the method applied to combinations that really are fully broken up; on combinations where
something survives, the direction can flip, and this says by how much it has to survive for that
to happen. -/
theorem residual_exceeds_return_iff (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    R < lossImputationTotalWithResidual n R w rho
      ↔ ∑ j : Fin n, rho j < ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j) := by
  have h := lossImputation_excess_with_residual n R w rho
  constructor <;> intro hh <;> linarith

/-- **A surviving share of our choosing, in his setting.** One unit of the return stays standing
after each breakage. The value `1` is ours: his worked example assumes total breakage, while his
general sentence above says that a portion survives. What the example then shows is the direction
of his complaint reversing on his own numbers. -/
def wieserResidual : Fin 3 → ℝ := fun _ => 1

/-- With a unit surviving every breakage, the same three elements and the same outside options
reckon to 9, not 12. -/
theorem wieser_residual_total_is_nine :
    lossImputationTotalWithResidual 3 10 wieserOutside wieserResidual = 9 := by
  rw [lossImputationTotalWithResidual_eq, wieser_outside_return]
  have hres : ∑ j : Fin 3, wieserResidual j = 3 := by
    simp [wieserResidual, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [hres]
  norm_num

/-- And 9 falls *below* the return of 10: the same procedure that over-counted by two under total
breakage now under-values the set. The defect the section above refutes is a property of the
full-breakage reckoning, not of loss-imputation applied to any complementary arrangement. -/
theorem wieser_residual_understates_return :
    lossImputationTotalWithResidual 3 10 wieserOutside wieserResidual < 10 := by
  rw [wieser_residual_total_is_nine]
  norm_num


#print axioms sum_erase_eq_total_sub
#print axioms lossImputationTotal_eq
#print axioms lossImputation_excess_eq_pred_mul_surplus
#print axioms lossImputation_exceeds_return
#print axioms lossImputation_exact_iff
#print axioms less_fallback_higher_valuation
#print axioms wieser_outside_return
#print axioms wieser_surplus_is_one
#print axioms wieser_loss_per_element
#print axioms wieser_total_is_twelve
#print axioms wieser_excess_is_two
#print axioms lossImputationTotalWithResidual_eq
#print axioms lossImputationTotal_eq_zero_residual
#print axioms lossImputation_excess_with_residual
#print axioms residual_exceeds_return_iff
#print axioms wieser_residual_total_is_nine
#print axioms wieser_residual_understates_return

end Econ.LossImputation
