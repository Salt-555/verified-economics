module
public import Mathlib
public section

/-!
# C0 spike: how to represent mixed strategies so Sion accepts them

Deliberately OUTSIDE the gated corpus (`scripts/check.sh` scans `Econ/` and `Verified/`
only). Nothing here is a claim. `sorry` marks an obligation whose SHAPE is the point, not
a gap to ship.

## Verdict of v1 (compiled, `lake env lean drafts/SimplexSpike.lean`, exit 1 in 6s)

The mathlib point-set simplex is deprecated and its replacement does not fit Sion:

- Every use of `stdSimplex`, `convex_stdSimplex`, `isCompact_stdSimplex`,
  `single_mem_stdSimplex` emits a multi-line deprecation notice pointing at
  `Convexity.StdSimplex`, whose type is
  `(R) → [LE R] → [AddCommMonoid R] → [One R] → Type → Type` — a TYPE of formal
  convex combinations, not a `Set (ι → 𝕜)`. Sion wants `X : Set E` with
  `Convex ℝ X` and `IsCompact X`, so the replacement object needs an embedding plus a
  compact-image argument before it can even be mentioned.
- The deprecated lemmas also take their section variables `(𝕜) (ι)` EXPLICITLY:
  `isCompact_stdSimplex` alone fails as a term (`Type mismatch`, needs
  `isCompact_stdSimplex ℝ (Fin m)`).
- Conclusion: building on that API buys a corpus full of deprecation noise plus one
  argument per fact about why the noise is allowed.

## VERDICT (compiled 8 times; `convex_mixed`, `nonempty_mixed`, payoff continuity,
## and the Sion glue's eight structural slots all elaborate; zero deprecation warnings)

**Define our own `mixed n : Set (Fin n -> R)`.** It plugs into
`Sion.exists_isSaddlePointOn` directly, the four obligations Sion then asks for are
ordinary-looking (`LowerSemicontinuousOn` / `QuasiconvexOn` / `UpperSemicontinuousOn` /
`QuasiconcaveOn` of the payoff on `mixed`), and nothing in the file warns.

`compact_mixed` is deliberately left NOT GREEN: two elaboration errors remain where it
rewrites `{p | forAll i, 0 <= p i}` into an `iInter`. Membership in `iInter` is not
defeq-unfolding in this pin, so the bare lambda pair `\h i => h i` does not typecheck;
C1 will phrase it with `Set.mem_iInter` from the start instead of discovering the name
under time pressure. Everything else the spike was for is settled.

### API facts this pin (mathlib `fc4f59e5`, Lean `v4.36.0`) paid for in compile cycles
- Continuity of a finite sum is `continuous_finsetSum`. BOTH `Finset.continuous_sum` and
  `Continuous.sum` are unknown constants here.
- `Finset.smul_sum` is stated `a \u2022 \u2211 = \u2211 a \u2022`, so pulling a scalar OUT of a sum
  needs the right-to-left direction.
- `IsClosed.inter ?_ ?_` with unannotated sets stalls class resolution on
  `TopologicalSpace ?m`. Annotate the sets, or build the two facts separately.
- For a level set, `isClosed_eq hf hg` beats `isClosed_singleton.preimage`: the latter
  leaves `f \u207b\u00b9' {{{1}}}` which does not `simpa` away to `{x | f x = 1}`.
- `Set.mem_Icc` is ambiguous with `Convex.mem_Icc`; and membership of a function type in an
  `Icc` is pointwise by defeq, so `\u27e8fun i => ..., fun i => ...\u27e9` works while `intro i` after
  `rw [Set.mem_Icc]` does not.
- `p \u2208 mixed n` for a `def`-ed set of binders does not project: destructure through an
  ascription, `obtain \u27e8h1, h2\u27e9 : (forAll i, 0 <= p i) \u2227 \u2211 i, p i = 1 := hp`.

## Decision under test in v2

Define our own `mixed n : Set (Fin n → ℝ)` and prove convex / nonempty / compact
locally: no deprecated names, warning-free build, and the object gets the name the
economics wants. The three proofs are each a few lines; if they are, this is strictly
better than either mathlib option.

Run: `lake env lean drafts/SimplexSpike.lean`
-/

open Set BigOperators Convex Topology Filter

noncomputable section

/-! ## Instance probes: does the Pi type carry what `IsCompact` and Sion need? -/

example (n : ℕ) : CompactIccSpace (Fin n → ℝ) := by infer_instance

example (n : ℕ) : IsTopologicalAddGroup (Fin n → ℝ) := by infer_instance

example (n : ℕ) : ContinuousSMul ℝ (Fin n → ℝ) := by infer_instance

/-! ## The object -/

/-- Mixed strategies over `n` pure strategies: probability vectors on `Fin n`. -/
def mixed (n : ℕ) : Set (Fin n → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 }

theorem mem_mixed (n : ℕ) (p : Fin n → ℝ) :
    p ∈ mixed n ↔ ((∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1) := Iff.rfl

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

theorem nonempty_mixed (n : ℕ) [NeZero n] : (mixed n).Nonempty := by
  refine ⟨fun _ => (1:ℝ) / n, fun _ => div_nonneg zero_le_one (Nat.cast_nonneg n), ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast NeZero.ne n)

theorem compact_mixed (n : ℕ) : IsCompact (mixed n) := by
  have hsub : mixed n ⊆ Icc (0 : Fin n → ℝ) 1 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ : (∀ i, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 := hp
    refine ⟨fun i => hp1 i, ?_⟩
    intro i
    have hle : p i ≤ ∑ j : Fin n, p j :=
      Finset.single_le_sum (fun j _ => hp1 j) (Finset.mem_univ i)
    rwa [hp2] at hle
  -- Closedness is proved directly (nonneg coordinates = intersection of closed half-spaces;
  -- total mass one = a closed level set), then sandwiched into the compact box. Every set is
  -- annotated: bare `IsClosed.inter ?_ ?_` leaves the sets as metavariables and stalls
  -- resolution of TopologicalSpace.
  have hnonneg : IsClosed {p : Fin n → ℝ | ∀ i, 0 ≤ p i} := by
    have hset : {p : Fin n → ℝ | ∀ i, 0 ≤ p i} = ⋂ i : Fin n, {p : Fin n → ℝ | 0 ≤ p i} := by
      ext p
      exact ⟨fun h i => h i, fun h i => h i⟩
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

/-! ## The payoff, and Sion's four analytic obligations on OUR set. -/

/-- Expected payoff of matrix game `A`: row player mixes `p`, column player mixes `q`. -/
def pay (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, p i * A i j * q j

variable (A : Fin m → Fin n → ℝ) [NeZero m] [NeZero n]

example : Continuous fun pq : (Fin m → ℝ) × (Fin n → ℝ) => pay A pq.1 pq.2 := by
  have hf (i : Fin m) : Continuous fun pq : (Fin m → ℝ) × (Fin n → ℝ) => pq.1 i :=
    (continuous_apply i).comp continuous_fst
  have hg (j : Fin n) : Continuous fun pq : (Fin m → ℝ) × (Fin n → ℝ) => pq.2 j :=
    (continuous_apply j).comp continuous_snd
  unfold pay
  refine continuous_finsetSum (s := Finset.univ) fun i _ =>
    continuous_finsetSum (s := Finset.univ) fun j _ => ?_
  exact ((hf i).mul continuous_const).mul (hg j)

example (p : Fin m → ℝ) :
    ConcaveOn ℝ (mixed n) (fun q => pay A p q) := by
  sorry

example (q : Fin n → ℝ) :
    ConvexOn ℝ (mixed m) (fun p => pay A p q) := by
  sorry

/-- The glue, with `mixed` in place of the deprecated simplex. Ten explicit arguments,
in the order of the `Real` section of Mathlib/Topology/Sion.lean:
`ne_X cX kX hfy hfy' cY ne_Y kY hfx hfx'`. -/
example : ∃ p ∈ mixed m, ∃ q ∈ mixed n,
    IsSaddlePointOn (mixed m) (mixed n) (pay A) p q := by
  refine Sion.exists_isSaddlePointOn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact nonempty_mixed m
  · exact convex_mixed m
  · exact compact_mixed m
  · trace_state
    intro y hy
    sorry
  · trace_state
    intro y hy
    sorry
  · exact convex_mixed n
  · exact nonempty_mixed n
  · exact compact_mixed n
  · trace_state
    intro x hx
    sorry
  · trace_state
    intro x hx
    sorry

end noncomputable section
