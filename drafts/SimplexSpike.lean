module
public import Mathlib
public section

/-!
# C0 spike: which simplex API glues to Sion?

Deliberately OUTSIDE the gated corpus: `scripts/check.sh` scans `Econ/` and `Verified/`
only. Nothing here is a claim. The single question is which mathlib simplex object
instantiates `Sion.exists_isSaddlePointOn` with the least friction, and how noisy the
deprecation warnings are. The `sorry`s are load-bearing placeholders, on purpose; they
exist so the four hard obligations can be printed instead of guessed at.

Run with: `lake env lean drafts/SimplexSpike.lean`
-/

open Set BigOperators Convex Topology Filter

noncomputable section

/-- Expected payoff of the matrix game `A`: row player mixes `p`, column player mixes `q`.
Bilinear, hence continuous, hence both semicontinuities are free. -/
def pay (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, p i * A i j * q j

variable (A : Fin m → Fin n → ℝ) [NeZero m] [NeZero n]

/-! ## 1. The three easy facts, through the deprecated point-set API. -/

example : Convex ℝ (stdSimplex ℝ (Fin m)) := convex_stdSimplex ℝ _

example : IsCompact (stdSimplex ℝ (Fin m)) := isCompact_stdSimplex

example : IsCompact (stdSimplex ℝ (Fin n)) := isCompact_stdSimplex

example : (stdSimplex ℝ (Fin m)).Nonempty := ⟨Pi.single 0 1, single_mem_stdSimplex _⟩

example : (stdSimplex ℝ (Fin n)).Nonempty := ⟨Pi.single 0 1, single_mem_stdSimplex _⟩

/-! ## 2. Payoff continuity as a function of the pair, which is where the semicontinuities
come from. If this is one tactic, Sion's four analytic hypotheses are all cheap. -/

example : Continuous fun pq : (Fin m → ℝ) × (Fin n → ℝ) => pay A pq.1 pq.2 := by
  unfold pay
  continuity

/-! ## 3. Linear in each argument. `ConvexOn` + `ConcaveOn` both imply the quasiconvex /
quasiconcave hypotheses Sion actually asks for, so these two lines decide whether that
route exists at all. -/

example (p : Fin m → ℝ) :
    ConcaveOn ℝ (stdSimplex ℝ (Fin n)) (fun q => pay A p q) := by
  unfold pay
  sorry

example (q : Fin n → ℝ) :
    ConvexOn ℝ (stdSimplex ℝ (Fin m)) (fun p => pay A p q) := by
  unfold pay
  sorry

/-! ## 4. The glue. Does `Sion.exists_isSaddlePointOn` accept these sets at all, and what
exactly is owed? `trace_state` prints each obligation instead of guessing its shape. -/

example : ∃ p ∈ stdSimplex ℝ (Fin m), ∃ q ∈ stdSimplex ℝ (Fin n),
    IsSaddlePointOn (stdSimplex ℝ (Fin m)) (stdSimplex ℝ (Fin n)) (pay A) p q := by
  -- argument order, from the `Real` section of Mathlib/Topology/Sion.lean:
  --   ne_X  cX  kX  hfy  hfy'  cY  ne_Y  kY  hfx  hfx'
  refine Sion.exists_isSaddlePointOn ?neX ?cX ?kX ?hfy ?hfy' ?cY ?neY ?kY ?hfx ?hfx'
  · exact ⟨Pi.single 0 1, single_mem_stdSimplex _⟩
  · exact convex_stdSimplex ℝ _
  · exact isCompact_stdSimplex
  · trace_state
    intro y hy
    sorry
  · trace_state
    intro y hy
    sorry
  · exact convex_stdSimplex ℝ _
  · exact ⟨Pi.single 0 1, single_mem_stdSimplex _⟩
  · exact isCompact_stdSimplex
  · trace_state
    intro x hx
    sorry
  · trace_state
    intro x hx
    sorry

end noncomputable section
