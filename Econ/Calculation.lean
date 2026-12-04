/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

public section

namespace Econ.Calculation

/-!
# One metric, two scarce things: Mises's P/Q example as a theorem

Source statement, verbatim (Mises, *Economic Calculation in the Socialist Commonwealth*, the 1920
essay; opened by me in `~/.hermes/cache/scratch/mises-tmc/ECSC.txt` lines 1364–1397, acquisition
recorded in `docs/citations.md` §5):

> The consideration of the natural condition of production suffices only in so far as it is
> reflected in the amount of labor socially necessary. But it is in this respect that valuation in
> terms of labor fails. **It leaves the employment of material factors of production out of
> account.** Let the amount of socially necessary labor time required for the production of each of
> the commodities P and Q be 10 hours. Further, in addition to labor the production of both P and Q
> requires the raw material a, a unit of which is produced by an hour's socially necessary labor;
> 2 units of a and 8 hours' labor are used in the production of P, and one unit of a and 9 hours'
> labor in the production of Q. **In terms of labor P and Q are equivalent, but in value terms P is
> more valuable than Q. The former is false**, and only the latter corresponds to the nature and
> purpose of calculation.

Mises names a **second defect** two sentences later (line 1398): "the ignoring of the different
qualities of labor." Both defects are the same mathematical shape, so both are proved here from one
general result.

## What is proved

One theorem carries the whole thing, and it is a negative: **if a metric identifies two bundles
that feasibility separates, then no test on the metric decides feasibility**
(`no_metric_only_criterion`). Mises's P/Q is an instance with his own numbers
(`labour_metric_cannot_decide_material_scarcity`), and the different-qualities defect is another
(`hours_metric_cannot_decide_quality_scarcity`). Alongside them:

* `metric_decides_iff_constant_on_fibres` — the exact condition under which *any* metric can decide
  feasibility: the predicate must be constant on the metric's fibres. This, and not any condition
  stated in terms of "which factor is binding", is the real answer to "when is a one-factor metric
  enough?"
* `one_factor_world_metric_decides` — a concrete positive case: if the second factor is **absent
  from every candidate** (`x.mat = 0`), the labour number decides executability.

## Why this file does not use the phrase "the only binding constraint"

`docs/citations.md` §4d records a finding that forbids it. In Mises's own accounting a unit of `a`
costs one labour-hour plus a free gift from a scarce natural stratum, so under his premise
`v(P) = v(Q)` that stratum's multiplier is pinned at **zero**: it is binding and rentless at the
same time. His example therefore needs **positive scarcity rent** to do its work, and "the metric
fails exactly when another factor is the binding constraint" is false as phrased. Nothing here is
phrased that way. The honest general condition is fibre-constancy (proved); the honest concrete
case is absence of the second factor (proved); and the rent mechanism is not modelled in this file
at all.

## Faithfulness: what this file does NOT claim

* It proves the labour metric **cannot decide executability**. It does not prove Mises's claim that
  "in value terms P is more valuable than Q": nothing here defines value, and no theorem compares
  P's and Q's *worth*, only their fit against a supply.
* The supplies `⟨9, 1⟩` and the skill-mix numbers are **ours**; Mises gives no supplies, only that
  the material is "only present in such quantities that it becomes an object of economizing." Our
  choice makes the second factor bind while the first does not, which is the case he is describing.
* **No ownership hypothesis appears in any statement here**, and no theorem is about socialism,
  incentives, information or planning failure. Whether the conclusion about calculation supports the
  further conclusion about private ownership of the means of production is a separate argument that
  this file does not conduct; `docs/austrian-map.md` §4 keeps the two apart.
* Factors are fixed-coefficient requirements in whole units. No substitution between techniques, no
  price system, no programme to minimise. The claim is about a *metric's* resolution, not about an
  economy's equilibrium.
-/

/-- An input bundle: hours of labour, units of a material factor. -/
structure Bundle where
  labour : ℕ
  mat : ℕ

/-- **Feasibility against two supplies.** Both factors must be available; `S` records how much of
each there is. -/
@[expose] def fits (S : Bundle) (x : Bundle) : Prop :=
  x.labour ≤ S.labour ∧ x.mat ≤ S.mat

/-- **Socially necessary labour time**: direct hours plus the hours embodied in the material used,
at `mu` hours per unit of material. Mises's metric. -/
@[expose] def embodied (mu : ℕ) (x : Bundle) : ℕ := x.labour + mu * x.mat

/-! ## The general negative -/

/-- **Exactly when a metric can decide feasibility**: when the predicate is constant on the
metric's fibres. Stated as an if and only if because the negative above is only half the fact, and
this is the half that says what a metric would have to do. -/
theorem metric_decides_iff_constant_on_fibres {α : Type} (feas : α → Prop) (metric : α → ℕ) :
    (∃ c : ℕ → Prop, ∀ x, feas x ↔ c (metric x)) ↔
      (∀ x y, metric x = metric y → (feas x ↔ feas y)) := by
  constructor
  · rintro ⟨c, hc⟩ x y hxy
    have hcv : c (metric x) ↔ c (metric y) := by rw [hxy]
    exact ⟨fun e => (hc y).mpr (hcv.mp ((hc x).mp e)), fun e => (hc x).mpr (hcv.mpr ((hc y).mp e))⟩
  · intro h
    refine ⟨fun n => ∃ x, metric x = n ∧ feas x, fun x => ?_⟩
    constructor
    · intro hx; exact ⟨x, rfl, hx⟩
    · rintro ⟨y, hm, hy⟩
      have key : feas y ↔ feas x := h y x hm
      exact key.mp hy

/-- **If the metric identifies two bundles that feasibility separates, no test on the metric
decides feasibility.** A test reads the metric and nothing else, so equal metric values must get
equal verdicts — and here they do not. This is the **executability** content of Mises's "it leaves the
employment of material factors of production out of account"; we do not claim it is the whole of what
he meant, because the sentence he draws from that example ("in value terms P is more valuable than Q.
The former is false", printed p. 28) is a claim about comparative value, and no value concept is
defined in this file — see the Faithfulness section above. It is the forward direction of
`metric_decides_iff_constant_on_fibres` read against a separating pair: the characterization is the
load-bearing result and this is its corollary, not a second idea. -/
theorem no_metric_only_criterion {α : Type} (feas : α → Prop) (metric : α → ℕ)
    (x y : α) (hmetric : metric x = metric y) (hx : feas x) (hy : ¬ feas y) :
    ¬ ∃ c : ℕ → Prop, ∀ z, feas z ↔ c (metric z) := by
  intro hex
  have hsep := (metric_decides_iff_constant_on_fibres feas metric).mp hex x y hmetric
  exact hy (hsep.mp hx)

/-! ## The positive half: one binding factor -/

/-- **In a one-factor world the metric decides.** Take the second factor away from every candidate
and feasibility becomes a test on the labour number alone, so the metric's resolution is exactly
enough. This is a *sufficient* case, deliberately stated as one: the exact condition is
`metric_decides_iff_constant_on_fibres`, and the header explains why "the only binding factor" is
not a condition this file is willing to state. -/
theorem one_factor_world_metric_decides (S : Bundle) :
    ∃ c : ℕ → Prop, ∀ x, x.mat = 0 → (fits S x ↔ c (embodied 1 x)) := by
  refine ⟨fun n => n ≤ S.labour, fun x hxmat => ?_⟩
  have hemb : embodied 1 x = x.labour := by simp [embodied, hxmat]
  rw [hemb]
  exact ⟨fun h => h.1, fun hl => ⟨hl, by rw [hxmat]; exact Nat.zero_le _⟩⟩

/-! ## Mises's P and Q, in his own numbers -/

/-- Mises's commodity **P**: 8 hours of labour and 2 units of the raw material `a`. -/
def P : Bundle := ⟨8, 2⟩

/-- Mises's commodity **Q**: 9 hours of labour and 1 unit of the raw material `a`. -/
def Q : Bundle := ⟨9, 1⟩

/-- A unit of `a` costs one hour of labour, which is Mises's own stipulation. -/
theorem unit_of_a_costs_one_hour : embodied 1 ⟨0, 1⟩ = 1 := rfl

/-- **P and Q are equivalent in terms of labour** — both 10 socially necessary hours. This is his
sentence "In terms of labor P and Q are equivalent", computed rather than asserted. -/
theorem mises_PQ_equivalent_in_labour_terms :
    embodied 1 P = 10 ∧ embodied 1 Q = 10 := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

/-- **They differ in the material factor**: P takes twice as much `a`. This is the "material
sub-stratum ... given by nature without any addition from man" that his argument says the labour
metric cannot see. -/
theorem mises_PQ_differ_in_material : Q.mat < P.mat := by decide

/-- The supplies this file uses (ours, not Mises's): 9 hours of labour, 1 unit of `a`. Labour is
slack for both commodities; only the material binds. -/
def S₀ : Bundle := ⟨9, 1⟩

/-- **At that supply Q is executable and P is not** — the tie in labour terms is a real
difference in executability. -/
theorem mises_PQ_feasibility_differs : fits S₀ Q ∧ ¬ fits S₀ P := by
  refine ⟨⟨by decide, by decide⟩, ?_⟩
  rintro ⟨-, hmat⟩
  exact absurd hmat (by decide)

/-- **Mises's first defect, as a theorem.** No criterion on socially necessary labour time decides
executability when a material factor is also scarce. -/
theorem labour_metric_cannot_decide_material_scarcity :
    ¬ ∃ c : ℕ → Prop, ∀ z, fits S₀ z ↔ c (embodied 1 z) :=
  no_metric_only_criterion (fits S₀) (embodied 1) Q P
    (by rw [mises_PQ_equivalent_in_labour_terms.1, mises_PQ_equivalent_in_labour_terms.2])
    mises_PQ_feasibility_differs.1 mises_PQ_feasibility_differs.2

/-! ## Mises's second defect: the different qualities of labour -/

/-- A labour mix: hours of skilled work and hours of unskilled work. -/
structure Mix where
  skilled : ℕ
  plain : ℕ

/-- Counting hours, ignoring quality: what Mises says the labour metric does. -/
@[expose] def hours (m : Mix) : ℕ := m.skilled + m.plain

/-- Executability against the available supply of each quality. -/
@[expose] def fitsMix (S : Mix) (m : Mix) : Prop :=
  m.skilled ≤ S.skilled ∧ m.plain ≤ S.plain

/-- Two tasks with the same total hours: one needs only unskilled work, the other only skilled. -/
def lightOnSkill : Mix := ⟨0, 10⟩

/-- The skill-hungry task: all ten hours skilled. -/
def heavyOnSkill : Mix := ⟨10, 0⟩

/-- The available labour: 5 hours skilled, 10 unskilled. Ours, not Mises's. -/
def S₁ : Mix := ⟨5, 10⟩

/-- **Same hour count, different executability**: 10 hours each, but the skill-hungry task cannot
be done with 5 skilled hours. -/
theorem equal_hours_unequal_executability :
    hours lightOnSkill = hours heavyOnSkill ∧
      fitsMix S₁ lightOnSkill ∧ ¬ fitsMix S₁ heavyOnSkill := by
  refine ⟨by decide, ⟨by decide, by decide⟩, ?_⟩
  rintro ⟨hsk, -⟩
  exact absurd hsk (by decide)

/-- **Mises's second defect, as a theorem.** No criterion on a headcount of hours decides
executability when labour qualities are separately scarce. Same shape as the material case, which
is why Mises could list them as two instances of one failure. -/
theorem hours_metric_cannot_decide_quality_scarcity :
    ¬ ∃ c : ℕ → Prop, ∀ m, fitsMix S₁ m ↔ c (hours m) :=
  no_metric_only_criterion (fitsMix S₁) hours lightOnSkill heavyOnSkill
    equal_hours_unequal_executability.1
    equal_hours_unequal_executability.2.1
    equal_hours_unequal_executability.2.2

/-! ## Audit -/

#print axioms no_metric_only_criterion
#print axioms metric_decides_iff_constant_on_fibres
#print axioms one_factor_world_metric_decides
#print axioms unit_of_a_costs_one_hour
#print axioms mises_PQ_equivalent_in_labour_terms
#print axioms mises_PQ_differ_in_material
#print axioms mises_PQ_feasibility_differs
#print axioms labour_metric_cannot_decide_material_scarcity
#print axioms equal_hours_unequal_executability
#print axioms hours_metric_cannot_decide_quality_scarcity

end Econ.Calculation
