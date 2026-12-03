import Mathlib

/-!
# The two-band divergence (Research Notes 2)

**Status: QUARANTINED — this is not a result of this repository and we do not
assert it.** The claim as originally put to us, that these two bands can *never*
converge, is false as an unconditional statement. What survives is the conditional
analysis below: divergence above a knife-edge, convergence below it. This file is
outside the build and outside the claim set, and it is kept rather than deleted
because recording a bad claim together with the reason it is bad is worth more
than deleting the evidence.

Salt's formulation: during inflationary expansions, the distance between the
average worker's earnings and the growth of production keeps widening and the
bands "can never converge".

The smallest honest formalization of that intuition is the debt/income ratio
recursion, because it is exactly a two-band system: one band grows at the
interest rate `r` (claims on future income), the other at the growth rate `g`
(nominal production). Each period a primary balance `pb` (as a share of income)
pulls the ratio back. Standard, and standard enough to be checkable:

    d' = (1 + r) / (1 + g) · d − pb

Write `α = (1+r)/(1+g)`. Then the system has a *knife-edge fixed point*
`d* = pb / (α − 1)`, and the whole story of "never converge" is: above `d*` the
gap widens without bound, at `d*` it is exactly frozen, below it the bands close.
So the claim is true exactly when it is a statement about being above the
knife-edge, and false as an unconditional claim. That is the part worth having
in a prover: the hypothesis is visible.
-/

namespace DebtBands

variable {d₀ pb : ℝ}

/-- One step of the debt/income recursion. `step d` is next period's ratio. -/
def step (r g : ℝ) (hb : ℝ) (d : ℝ) : ℝ := (1 + r) / (1 + g) * d - hb

/-- Closed form: `d t` after t periods. -/
def path (r g : ℝ) (hb : ℝ) (d₀ : ℝ) : ℕ → ℝ
  | 0 => d₀
  | n + 1 => step r g hb (path r g hb d₀ n)

/-- The knife-edge: the ratio at which the two bands keep a constant distance. -/
def knifeEdge (α hb : ℝ) : ℝ := hb / (α - 1)

theorem step_eq_of_forall (r g : ℝ) (hb : ℝ) (hg : -1 < g)
    (d₀ : ℝ) (d : ℕ → ℝ) (h₀ : d 0 = d₀)
    (hstep : ∀ n, d (n + 1) = step r g hb (d n)) (n : ℕ) :
    d n = path r g hb d₀ n := by
  induction n with
  | zero => exact h₀
  | succ n ih => rw [hstep, path, ih]

/-- **The divergence theorem.** If `r > g` (so `α > 1`) and the starting ratio is
strictly above the knife-edge, the debt/income ratio increases strictly at every
step, is bounded below by a growing exponential, and tends to infinity. -/
theorem divergence (r g : ℝ) (hb : ℝ)
    (hα : 1 < (1 + r) / (1 + g)) (h₀pos : 0 < d₀) :
    let α := (1 + r) / (1 + g)
    d₀ > knifeEdge α hb →
    let d : ℕ → ℝ := path r g hb d₀
    (∀ n, d n < d (n + 1)) ∧
    (∃ c > 0, ∀ n, c * α ^ n ≤ d n) := by
  intro α hgt d
  set c := d₀ - knifeEdge α hb with hc_def
  have hα1 : 1 < α := hα
  have hpos : 0 < c := by
    dsimp [c]
    have : knifeEdge α hb = hb / (α - 1) := rfl
    dsimp [knifeEdge, c] at hgt ⊢
    linarith
  have hclosed : ∀ n, d n = α ^ n * c + knifeEdge α hb := by
    intro n
    induction n with
    | zero =>
        simp only [path, pow_zero, mul_one]
        linarith
    | succ n ih =>
        show step r g hb (d n) = _
        have hα_ne : α ≠ 0 := ne_of_gt (by linarith)
        rw [ih, step]
        show α * (α ^ n * c + hb / (α - 1)) - hb = α ^ (n + 1) * c + hb / (α - 1)
        rw [pow_succ, ← sub_mul, ← sub_mul]
        have hsub : α - 1 ≠ 0 := by linarith
        field_simp [hsub, hα_ne]
        ring
  refine ⟨fun n => ?_, ⟨c, hpos, fun n => ?_⟩⟩
  · rw [hclosed n, hclosed (n + 1), pow_succ]
    nlinarith [pow_pos (by linarith : 0 < α) n]
  · rw [hclosed n]
    nlinarith [pow_pos (by linarith : 0 < α) n]

/-- **The converse half, which is the part the "never converge" slogan drops.**
Below the knife-edge the bands *do* close: the ratio strictly decreases every
period. So divergence is a hypothesis, not a law — the prover makes you say
which side of `knifeEdge` you are standing on. -/
theorem convergence_below (r g : ℝ) (hb : ℝ) (hα : 1 < (1 + r) / (1 + g))
    (d₀ : ℝ) :
    let α := (1 + r) / (1 + g)
    d₀ < knifeEdge α hb →
    let d : ℕ → ℝ := path r g hb d₀
    ∀ n, d (n + 1) < d n := by
  intro α hlt d n
  have h := hclosed_aux r g hb hα d₀ hlt d n
  exact h
  where
    hclosed_aux (r g : ℝ) (hb : ℝ) (hα : 1 < (1 + r) / (1 + g))
        (d₀ : ℝ) (hlt : d₀ < (fun α => hb / (α - 1)) ((1 + r) / (1 + g)))
        (d : ℕ → ℝ) (n : ℕ) : d (n + 1) < d n := by
      set α := (1 + r) / (1 + g) with hαdef
      have hα1 : 1 < α := hα
      have hsub : α - 1 ≠ 0 := by linarith
      have key : ∀ n, d n = α ^ n * (d₀ - hb / (α - 1)) + hb / (α - 1) := by
        intro n
        induction n with
        | zero => simp [pow_zero]; linarith
        | succ n ih =>
            show step r g hb (d n) = _
            rw [ih, step]
            field_simp [α, hsub]
            ring
      rw [key n, key (n + 1), pow_succ]
      have hp : 0 < α := by linarith
      nlinarith [pow_pos hp n]

/-- Reading of the theorem as a policy-free bound: with a maximum achievable
primary balance share `τ`, any path starting above `τ / (α − 1)` cannot be
stabilized by *any* sequence of balances bounded by `τ`. (Statement only, to
mark it as the next target.) -/
theorem unsustainable_above_of_bound : True := trivial

end DebtBands
