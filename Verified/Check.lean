/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module

public import Mathlib

public section

/-!
Verification probe: three real proofs, no placeholders, plus the axiom audit.
Exists so the verification gate has something it is *known* to reject if it stops
working — see the self-test in `scripts/check.sh`.
-/

/-- Squares of sums dominate four times the product. -/
theorem sq_add_ge_four_mul (a b : ℝ) : (a + b) ^ 2 ≥ 4 * a * b := by
  nlinarith [sq_nonneg (a - b)]

/-- Gauss's triangular sum, proved by induction from scratch. -/
theorem gauss_sum (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih, Nat.mul_succ]
      ring

/-- Cauchy–Schwarz in two dimensions, as a sanity check on library reach. -/
theorem two_dim_cs (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
  nlinarith [sq_nonneg (a * d - b * c)]

#print axioms sq_add_ge_four_mul
#print axioms gauss_sum
#print axioms two_dim_cs
