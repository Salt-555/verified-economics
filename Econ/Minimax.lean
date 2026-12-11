/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module
public import Mathlib

/-!
# Von Neumann's minimax theorem for finite zero-sum games, via Sion

Every finite two-player zero-sum game has a saddle point in mixed strategies:
there are probability mixes `p` for the row player and `q` for the column player
such that neither can improve their expected payoff by switching unilaterally.
This is von Neumann's 1928 minimax theorem, proved here by instantiating Sion's
fixed-point theorem to the bilinear payoff on a hand-rolled simplex.

**Source.** von Neumann, J. (1928), "Zur Theorie der Gesellschaftsspiele",
*Math. Ann.* 100: 295–360; Sion, M. (1958), "On general minimax theorems",
*Pacific J. Math.* 8(1): 171–176. The route is mathlib's
`Sion.exists_isSaddlePointOn` (`Mathlib/Topology/Sion.lean`), which this file
applies to matrix games.

**Provenance.** This file closes `drafts/SimplexSpike.lean`. That spike settled
the representation question: mathlib's point-set simplex is deprecated at this
pin and its replacement (`Convexity.StdSimplex`) is a type of formal convex
combinations rather than a `Set`, so Sion's `Set`-based API cannot consume it
directly. The spike therefore defines its own `mixed n` simplex and proves it
convex, nonempty and compact; this file adds Sion's four analytic obligations on
the bilinear payoff and the glue. The `mixed` and `pay` definitions are the
spike's, verbatim.

**Prior art, checked against the pinned mathlib (v4.36.0) on 2026-12-10.**
`Mathlib/Topology/Sion.lean` formalizes Sion's *general* minimax theorem and the
saddle-point form `exists_isSaddlePointOn`. A finite matrix-game specialization,
with a simplex that fits Sion's `Set`-based hypotheses, is not present in the
pinned mathlib as a standalone theorem; that is the gap this file fills. A
broader external prior-art sweep across Lean/Isabelle libraries was not run for
this file, so the claim is limited to the pinned mathlib.

**What this file does not claim.** Von Neumann's theorem is classical; the value
here is the machine-checked certificate in this corpus's style, with the axiom
audit at the standard three (`propext`, `Classical.choice`, `Quot.sound`) and no
`sorry`. The theorem itself is not new. It contains no economic claim beyond
game theory: it is the game-theoretic foundation on which the search-theoretic
money work (`Econ/Medium.lean`, Kiyotaki–Wright) and any future equilibrium
existence result would stand.
-/

public section

open Set BigOperators Finset Topology

namespace Minimax

/-- Mixed strategies over `n` pure strategies: probability vectors on `Fin n`. -/
noncomputable def mixed (n : ℕ) : Set (Fin n → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 }

/-- Expected payoff of the matrix game `A`: the row player mixes `p`, the column
player mixes `q`. The row player maximizes this quantity, the column player
minimizes it. -/
noncomputable def pay {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, p i * A i j * q j

theorem nonempty_mixed (n : ℕ) [NeZero n] : (mixed n).Nonempty := by
  refine ⟨fun _ => (1 : ℝ) / n, fun _ => div_nonneg zero_le_one (Nat.cast_nonneg n), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast NeZero.ne n)
#print axioms nonempty_mixed

theorem convex_mixed (n : ℕ) : Convex ℝ (mixed n) := by
  intro p hp q hq a b ha hb hab
  obtain ⟨hp1, hp2⟩ : (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 := hp
  obtain ⟨hq1, hq2⟩ : (∀ i, 0 ≤ q i) ∧ ∑ i : Fin n, q i = 1 := hq
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hp1 i, hq1 i]
  · have h1 : ∑ i : Fin n, (a • p + b • q) i = ∑ i : Fin n, (a • p i + b • q i) :=
      Finset.sum_congr rfl fun i _ => by simp [Pi.add_apply, Pi.smul_apply]
    rw [h1, Finset.sum_add_distrib]
    rw [← Finset.smul_sum, ← Finset.smul_sum, hp2, hq2]
    simp only [smul_eq_mul, mul_one]
    linarith
#print axioms convex_mixed

theorem compact_mixed (n : ℕ) : IsCompact (mixed n) := by
  have hsub : mixed n ⊆ Icc (0 : Fin n → ℝ) 1 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ : (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 := hp
    refine ⟨fun i => hp1 i, ?_⟩
    intro i
    have hle : p i ≤ ∑ j : Fin n, p j :=
      Finset.single_le_sum (fun j _ => hp1 j) (Finset.mem_univ i)
    rwa [hp2] at hle
  have hnonneg : IsClosed {p : Fin n → ℝ | ∀ i, 0 ≤ p i} := by
    have hset : {p : Fin n → ℝ | ∀ i, 0 ≤ p i} = ⋂ i : Fin n, {p : Fin n → ℝ | 0 ≤ p i} := by
      ext p
      simp [Set.mem_iInter]
    rw [hset]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
  have hmass : IsClosed {p : Fin n → ℝ | ∑ i : Fin n, p i = 1} := by
    have hcont : Continuous (fun p : Fin n → ℝ => ∑ i : Fin n, p i) :=
      continuous_finsetSum (s := Finset.univ) fun i _ => continuous_apply i
    exact isClosed_eq hcont continuous_const
  have hclosed : IsClosed (mixed n) := by
    show IsClosed ({p : Fin n → ℝ | ∀ i, 0 ≤ p i} ∩ {p : Fin n → ℝ | ∑ i : Fin n, p i = 1})
    exact hnonneg.inter hmass
  exact (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1)).of_isClosed_subset hclosed hsub
#print axioms compact_mixed

variable {m n : ℕ}

theorem pay_eq_dot (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (x : Fin m → ℝ) :
    pay A x y = ∑ i : Fin m, x i * ∑ j : Fin n, A i j * y j := by
  simp only [pay]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j : Fin n, x i * A i j * y j = ∑ j : Fin n, x i * (A i j * y j) := by
    congr; ext j; ring
  rw [h1, ← Finset.mul_sum]
#print axioms pay_eq_dot

theorem pay_eq_dot_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    pay A x y = ∑ j : Fin n, (∑ i : Fin m, x i * A i j) * y j := by
  simp only [pay]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
#print axioms pay_eq_dot_right

theorem pay_left_combo (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (x1 x2 : Fin m → ℝ)
    (a b : ℝ) :
    pay A (a • x1 + b • x2) y = a * pay A x1 y + b * pay A x2 y := by
  simp only [pay_eq_dot]
  have h1 : ∑ i : Fin m, (a • x1 + b • x2) i * ∑ j : Fin n, A i j * y j =
      ∑ i : Fin m, (a * (x1 i * ∑ j : Fin n, A i j * y j) +
        b * (x2 i * ∑ j : Fin n, A i j * y j)) := by
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
#print axioms pay_left_combo

theorem pay_right_combo (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y1 y2 : Fin n → ℝ)
    (a b : ℝ) :
    pay A x (a • y1 + b • y2) = a * pay A x y1 + b * pay A x y2 := by
  simp only [pay_eq_dot_right]
  have h1 : ∑ j : Fin n, (∑ i : Fin m, x i * A i j) * (a • y1 + b • y2) j =
      ∑ j : Fin n, (a * ((∑ i : Fin m, x i * A i j) * y1 j) +
        b * ((∑ i : Fin m, x i * A i j) * y2 j)) := by
    refine Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
#print axioms pay_right_combo

theorem continuous_pay_left (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    Continuous fun x : Fin m → ℝ => pay A x y := by
  simp only [pay]
  refine continuous_finsetSum (s := Finset.univ) fun i _ =>
    continuous_finsetSum (s := Finset.univ) fun j _ => ?_
  exact ((continuous_apply i).mul continuous_const).mul continuous_const
#print axioms continuous_pay_left

theorem continuous_pay_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) :
    Continuous fun y : Fin n → ℝ => pay A x y := by
  simp only [pay]
  refine continuous_finsetSum (s := Finset.univ) fun i _ =>
    continuous_finsetSum (s := Finset.univ) fun j _ => ?_
  exact continuous_const.mul (continuous_apply j)
#print axioms continuous_pay_right

theorem lsc_pay_left (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    LowerSemicontinuousOn (fun x => pay A x y) (mixed m) :=
  (continuous_pay_left A y).continuousOn.lowerSemicontinuousOn
#print axioms lsc_pay_left

theorem usc_pay_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) :
    UpperSemicontinuousOn (fun y => pay A x y) (mixed n) :=
  (continuous_pay_right A x).continuousOn.upperSemicontinuousOn
#print axioms usc_pay_right

theorem quasiconvex_pay_left (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    QuasiconvexOn ℝ (mixed m) fun x => pay A x y := by
  refine Convex.quasiconvexOn_of_convex_le (convex_mixed m) fun r => ?_
  intro x1 hx1 x2 hx2 a b ha hb hab
  have hx1' : pay A x1 y ≤ r := hx1
  have hx2' : pay A x2 y ≤ r := hx2
  have hcombo : pay A (a • x1 + b • x2) y = a * pay A x1 y + b * pay A x2 y :=
    pay_left_combo A y x1 x2 a b
  show pay A (a • x1 + b • x2) y ≤ r
  rw [hcombo]
  calc a * pay A x1 y + b * pay A x2 y
      ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hx1' ha) (mul_le_mul_of_nonneg_left hx2' hb)
    _ = (a + b) * r := by ring
    _ = r := by rw [hab, one_mul]
#print axioms quasiconvex_pay_left

theorem quasiconcave_pay_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) :
    QuasiconcaveOn ℝ (mixed n) fun y => pay A x y := by
  refine Convex.quasiconcaveOn_of_convex_ge (convex_mixed n) fun r => ?_
  intro y1 hy1 y2 hy2 a b ha hb hab
  have hy1' : r ≤ pay A x y1 := hy1
  have hy2' : r ≤ pay A x y2 := hy2
  have hcombo : pay A x (a • y1 + b • y2) = a * pay A x y1 + b * pay A x y2 :=
    pay_right_combo A x y1 y2 a b
  show r ≤ pay A x (a • y1 + b • y2)
  rw [hcombo]
  calc r = 1 * r := by rw [one_mul]
    _ = (a + b) * r := by rw [hab]
    _ = a * r + b * r := by ring
    _ ≤ a * pay A x y1 + b * pay A x y2 :=
      add_le_add (mul_le_mul_of_nonneg_left hy1' ha) (mul_le_mul_of_nonneg_left hy2' hb)
#print axioms quasiconcave_pay_right

/-- Von Neumann's minimax theorem for finite two-player zero-sum games, via Sion:
every matrix game has a saddle point in mixed strategies. -/
theorem exists_saddle_point_mixed {m n : ℕ} [NeZero m] [NeZero n] (A : Fin m → Fin n → ℝ) :
    ∃ p ∈ mixed m, ∃ q ∈ mixed n,
      IsSaddlePointOn (mixed m) (mixed n) (pay A) p q := by
  refine Sion.exists_isSaddlePointOn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact nonempty_mixed m
  · exact convex_mixed m
  · exact compact_mixed m
  · intro y hy
    exact lsc_pay_left A y
  · intro y hy
    exact quasiconvex_pay_left A y
  · exact convex_mixed n
  · exact nonempty_mixed n
  · exact compact_mixed n
  · intro x hx
    exact usc_pay_right A x
  · intro x hx
    exact quasiconcave_pay_right A x
#print axioms exists_saddle_point_mixed

end Minimax