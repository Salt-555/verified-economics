/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/

module

public import Mathlib

open Matrix

public section

namespace Econ.ImputationSystem

/-!
# Wieser's simultaneous imputation, and the condition he asserts but does not prove

Friedrich von Wieser, *Natural Value* (1893), Book III chapter v "The Principle of Solution",
printed p. 88. Against the marginal-costing-of-one-ingredient-at-a-time procedure he sets a
system of linear equations, in his own words and his own numerals (our extraction
`~/.hermes/cache/scratch/menger/wieser_nv_ucsb.txt` lines 5802-5809, printed p. 88):

> instead of the one equation x + y = 100, the following :—
> x + y = 100.
> 2z + 3z = 290.
> 4y + 5z = 590.
> Here x = 40, y = 60, and z = 70.

**The scan is wrong in the middle line and we correct it from the same book.** `2z + 3z = 290`
cannot be what Wieser wrote: read literally the three equations give (x, y, z) = (−60, 160, −10),
not the (40, 60, 70) he prints on the next line. The Editor's Preface by Commons, in the same
volume, restates the identical example with readable coefficients (line 526, printed p. xv):

> If x + y = 100, and 2x + 3z = 290, and 4y + 5z = 590, x = 40, y = 60, and z = 70.

So the middle equation is `2x + 3z = 290`. `wieser_system_satisfied` is the check: with that
reading his own triple solves his own system, and `A_det_is_neg_twenty_two` shows why he was
entitled to expect one answer.

And the doctrine he attaches to it, printed pp. 88-89 (lines 5836-5837): "The sum of all
the productive contributions exactly exhausts the value of the total return." That is what the
matrix equation says, coordinate by coordinate: each product's value is *exactly* the sum of the
contributions of the inputs that made it, with no residue left over -- which is precisely the
thing his criticism of Menger in `Econ/LossImputation.lean` says the loss method destroys.

## What is proved here

* `wieser_system_satisfied` -- his system, his triple: `A.mulVec wieserSolution = b`. Each row is
  one product's return exhausted by its inputs' contributions, so this is also his exhaustion
  sentence, verified rather than asserted.
* `A_det_is_neg_twenty_two` -- the determinant is −22, so non-zero.
* `imputation_unique` -- consequently no other assignment of values to x, y and z satisfies all
  three equations. Proved by elimination on the three coordinates, not by an inverse.
* `one_equation_never_determines` -- the failure he warns about, as an example: with one equation
  `x + y = 100` and two unknowns, both (40, 60) and (50, 50) serve. His condition "there must be
  at least as many equations as there are unknown quantities" is doing real work.

## Faithfulness: where this is not Wieser

He never writes a matrix, never says "determinant", and never computes anything beyond the one
triple he announces. The linear-algebra reading is ours; the numerals, the equations, the
solution and the exhaustion sentence are his, quoted above with line numbers. `imputation_unique`
is about the three displayed equations and nothing else: it is *not* a proof of the claim he
really wants, a footnote on printed p. 89 (lines 5879-5882): "There must be at least as many equations as
there are unknown quantities. Now this condition is certainly fulfilled." The second sentence is
an assertion about the actual extent of the field of production, and no theorem here touches it;
`one_equation_never_determines` shows only what the condition protects against. He also grants
immediately after the exhaustion sentence that "as a matter of fact, calculation can rarely be
made so exactly, and never so comprehensively" (lines 5839-5840) -- the system is an ideal of
determination, not a claim that a planner can run it.

## Which three neighbours this is not

The library survey behind `docs/citations.md` §6b records three objects nearby in name only,
and this file is none of them: `atlas-lean`'s `ProductExhaustion` is the Euler/Wicksteed
constant-returns identity for a differentiable `f` (`dotProduct_eq_mul_of_competitive_payments`);
their `InputOutput/` modules are the Leontief *quantity* system (`isGrossOutput_iff`, the
Neumann-series inverse); `praxeology-lean`'s `ordinal_backward_value_imputation` is a
single-agent ordinal fact. The object here is algebraic exhaustion of a *given finite valuation
system* written down by an author, plus the solvability condition he states -- no differentiability,
no quantities, no agent.
-/

/-! ## The system, transcribed -/

/-- **Wieser's coefficients**, printed p. 88. Row `i` lists the physical quantities of the three
productive powers entering combination `i`: `x` is the value of one hour (or unit) of the first
power, `y` of the second, `z` of the third. The first equation has coefficients `(1, 1, 0)`
because only the first two powers are at work in that combination. -/
@[expose] def A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 : ℝ), 1, 0; 2, 0, 3; 0, 4, 5]

/-- **The three anticipated returns**, printed p. 88: 100, 290, 590. -/
@[expose] def b : Fin 3 → ℝ := ![100, 290, 590]

/-- **Wieser's own answer**, printed p. 88: "Here x = 40, y = 60, and z = 70." -/
@[expose] def wieserSolution : Fin 3 → ℝ := ![40, 60, 70]

/-- **His system, his triple.** Multiplying out: 1·40 + 1·60 = 100; 2·40 + 3·70 = 290;
4·60 + 5·70 = 590. Since each row says "the value of this product equals the sum of the
contributions billed to it", the equation holding coordinate by coordinate *is* the exhaustion
claim of printed pp. 88-89 ("The sum of all the productive contributions exactly exhausts the
value of the total return", lines 5836-5837) for his three combinations: no residue anywhere, which is
exactly what the loss method of `Econ/LossImputation.lean` cannot deliver. -/
theorem wieser_system_satisfied : A.mulVec wieserSolution = b := by
  ext i
  fin_cases i
  · simp [A, b, wieserSolution, mulVec]
    norm_num
  · simp [A, b, wieserSolution, mulVec]
    norm_num
  · simp [A, b, wieserSolution, mulVec]
    norm_num

/-- **The determinant is −22**, so the system is non-singular. Computed from
`Matrix.det_fin_three`; the sign is irrelevant to what follows and is quoted because it is the
quantity a reader may want to check by hand. -/
theorem A_det_is_neg_twenty_two : A.det = -22 := by
  simp only [A, det_fin_three]
  norm_num

/-- **One imputation, not a family.** Wieser is entitled to announce a single triple for his
three equations: whatever assigns values to the three productive powers, if it pays every
combination exactly its return, it pays 40, 60 and 70. Proved by elimination on the coordinates,
so the argument is visible rather than hidden in an inverse: the three equations force
`z = 70` first, then `x` and `y`. -/
theorem imputation_unique (v : Fin 3 → ℝ) (hv : A.mulVec v = b) : v = wieserSolution := by
  have e1 : v 0 + v 1 = 100 := by
    have h := congrFun hv 0
    have hn : vecHead v + vecHead (vecTail v) = (100 : ℝ) := by
      simpa [A, b, mulVec, Fin.sum_univ_three] using h
    exact hn
  have e2 : 2 * v 0 + 3 * v 2 = 290 := by
    have h := congrFun hv 1
    have hn : 2 * vecHead v + 3 * vecHead (vecTail (vecTail v)) = (290 : ℝ) := by
      simpa [A, b, mulVec, Fin.sum_univ_three] using h
    exact hn
  have e3 : 4 * v 1 + 5 * v 2 = 590 := by
    have h := congrFun hv 2
    have hn : 4 * vecHead (vecTail v) + 5 * vecHead (vecTail (vecTail v)) = (590 : ℝ) := by
      simpa [A, b, mulVec, Fin.sum_univ_three] using h
    exact hn
  have hz : v 2 = 70 := by linarith
  have hx : v 0 = 40 := by linarith
  have hy : v 1 = 60 := by linarith
  funext i
  fin_cases i <;> simp [wieserSolution, hx, hy, hz]

/-! ## The condition he states, on a case he does not write -/

/-- **One combination, two unknowns**: the shape Wieser says will not work ("we should have two
unknown quantities and only one equation... the principle we have established would not work",
printed p. 101, lines 5934-5937). `C` is a single row `(1, 1)` and `c` the single return 100, so
any pair of contributions summing to 100 pays the combination exactly. -/
@[expose] def C : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]

/-- The single anticipated return of the one-combination case. -/
@[expose] def c : Fin 1 → ℝ := ![100]

/-- **The condition earns its place.** With one equation and two unknowns the imputation is not
merely unknown to us, it is not pinned down: (40, 60) and (50, 50) both pay the combination its
full 100. This is the machinery behind Wieser's "there must be at least as many equations as
there are unknown quantities" (printed p. 89, footnote 1, lines 5879-5882) -- and it is all the machinery his
text supplies, because his next sentence, "Now this condition is certainly fulfilled", is an
assertion about the size of the field of production that no theorem here touches. -/
theorem one_equation_never_determines :
    ∃ v w : Fin 2 → ℝ, C.mulVec v = c ∧ C.mulVec w = c ∧ v ≠ w := by
  refine ⟨![40, 60], ![50, 50], ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    simp [C, c, mulVec]
    norm_num
  · ext i
    fin_cases i
    simp [C, c, mulVec]
    norm_num
  · intro h
    have h0 := congrFun h 0
    simp at h0

/-! ## Audit -/

#print axioms wieser_system_satisfied
#print axioms A_det_is_neg_twenty_two
#print axioms imputation_unique
#print axioms one_equation_never_determines

end Econ.ImputationSystem
