/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module
public import Mathlib

/-!
# How many bits must an efficient protocol carry: Nisan–Segal Prop 2 (bit branch)

Nisan, N. & Segal, I. (2006), "The communication requirements of efficient allocations
and supporting prices", *J. Econ. Theory* 129(1): 192–224, §4 (pp. 202–204).

`Econ/Prices.lean` proves Proposition 1 — a protocol realizes the efficient allocation rule
**iff** its messages can be read as carrying supporting prices — over ONE shared valuation
space `V`. The counting results of §4 cannot be stated that way. Proposition 2 and its
corollary quantify over DISTINCT per-agent type spaces `U₁, …, U_N` (Corollary 1's "for each
`u₁ ∈ U₁` there exists a dual `u₂ ∈ U₂`"), which a single `V` forces to be equal. This file
is that generalization, and the first machine-checked piece of the paper's lower bound.

**The argument, in the paper's own order.** Definition 3 normalizes the state space so that
two states between which every agent's utility differs only by a constant are the same state.
On a normalized space, `U*` — the states at which every allocation is efficient, i.e. total
surplus is constant across allocations — is a *fooling set*: Lemma 1 shows two distinct states
of `U*` cannot share supporting prices. Proposition 1 then forces distinct states of `U*` to
receive distinct messages, so the message correspondence restricted to `U*` has an injective
selection, and the protocol "uses at least `|U*|` distinct messages" (p. 203). Translating
message count to bits: an efficient protocol transmits at least `log|U*|` bits.

**What is a hypothesis and what is proved.** Definition 3's quantitative form (a sup-norm
inequality, p. 202) is a ⚠ reconstruction in `docs/citations.md` — the text extraction that
produced our source drops its mathematical glyphs, and the repo's honesty rule forbids
entering a ⚠ formula as a fact. So it is NOT encoded. What Lemma 1's proof actually consumes
is Definition 3's verbatim prose consequence (p. 203): "a normalized state space `U` cannot
contain two distinct states between which each agent's utility differs only by a constant."
That consequence is carried as the named hypothesis `NormalizedStates`, visible in every
theorem statement that uses it, and listed as such in `docs/ledger.md`.

**Prior art, checked 2026-12-10.** No machine-checked proof of the §4 counting results
(Proposition 2, Corollary 1) was found in Lean or Isabelle outside this repository, whose own
Nisan–Segal content before this file was Proposition 1 in `Econ/Prices.lean`. The Rocq/Coq side
is covered only indirectly — the CoqEcon org was unreachable from this host, so "no Rocq
formalization exists" is unestablished rather than a finding (`docs/citations.md` §6b and C24).
GitHub code search, arXiv, and archive.org returned zero on 2026-12-10. The exact communication
burden for `N > 2` is still stated as an open problem in the publisher's own text (ScienceDirect `S0022053105000311`). This file therefore claims only
a formalization of the paper's finite (bit) branch in the heterogeneous setting — it does NOT
claim to resolve the `N > 2` dimension problem, which is a different (and open) statement.

**What this file does not claim.** As in `Prices.lean`: the model presupposes a numéraire with
free side-transfers, a known feasible set, and common knowledge of the admissible class. It
contains no money, no budget balance, no incentive constraint, and no claim about
institutions. Nothing here says markets outperform planning; the results concern what any
decision procedure that reliably reaches efficient allocations is forced to communicate.
-/

public section

open BigOperators Finset

namespace PriceBits

variable {K : Type} {N : Type} [Fintype N] [DecidableEq N]
variable {V : N → Type} [∀ i, Fintype (V i)]
variable {M : Type}

/-- The efficient allocation rule `F*` of §2.1: `Arg max_k Σᵢ uᵢk`. -/
def Efficient (u : N → K → ℝ) (k : K) : Prop :=
  ∀ k' : K, ∑ i : N, u i k' ≤ ∑ i : N, u i k

/-- Definition 2, eqs. (1) and (2). Personalized prices `p` and allocation `k` form a price
equilibrium in state `u` when (1) each agent's assigned allocation maximises his utility net
of his own announced prices, and (2) the allocation maximises the designer's revenue. -/
def PriceEquilibrium (u : N → K → ℝ) (p : N → K → ℝ) (k : K) : Prop :=
  (∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k) ∧
    (∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k)

/-! ## §2.2 Definition 1 with DISTINCT per-agent type spaces

The heterogeneous protocol: agent `i`'s acceptance set depends only on his own type `vᵢ ∈ V i`,
and the type spaces `V i` may differ across agents. This is the structure Corollary 1 needs and
`Econ/Prices.lean`'s single `V` cannot state. Privacy Preservation is built in exactly as in
`Prices.lean`: acceptance is indexed by one agent's own type, so `Λ(u) = ⋂ᵢ Λᵢ(uᵢ)` holds by
construction and is never an assumption. -/

/-- Definition 1's message game over DISTINCT per-agent type spaces `V i` and a message space
`M`. `accept` is indexed by one agent's own type, so Privacy Preservation (`Λ(u) = ⋂ᵢ Λᵢ(uᵢ)`)
is built in exactly as in `Econ/Prices.lean`, never an assumption. -/
structure HProtocol (N K : Type) (V : N → Type) (M : Type) where
  /-- `Λᵢ(vᵢ)`: the messages agent `i` finds acceptable at his own type. -/
  accept : (i : N) → V i → Set M
  /-- `h : M → K`, the allocation announced at each message. -/
  outcome : M → K

/-- The utility profile a type profile describes: agent `i` contributes `valuation i (u i)`. -/
def profile (valuation : (i : N) → V i → K → ℝ) (u : (i : N) → V i) : N → K → ℝ :=
  fun i => valuation i (u i)

/-- `Λ(u) = ⋂ᵢ Λᵢ(uᵢ)`: the messages every agent accepts at the type profile `u`. -/
def accepted (P : HProtocol N K V M) (u : (i : N) → V i) : Set M :=
  { m | ∀ i : N, m ∈ P.accept i (u i) }

/-- Definition 1's Existence clause: every type profile has an acceptable message. -/
def hasExistence (P : HProtocol N K V M) : Prop :=
  ∀ u : (i : N) → V i, (accepted P u).Nonempty

/-- `Λᵢ⁻¹(m)`: agent `i`'s types that accept message `m`. -/
def fibre (P : HProtocol N K V M) (i : N) (m : M) : Set (V i) :=
  { v | m ∈ P.accept i v }

/-- `uᵢk − uᵢk̂`: what agent `i`'s type is worth when allocation `k` is proposed, measured
against the allocation `k̂` the message announces. -/
def netValue (valuation : (i : N) → V i → K → ℝ) (i : N) (v : V i) (k khat : K) : ℝ :=
  valuation i v k - valuation i v khat

/-- `netValue` with the type argument left open, so the price construction is an image. -/
def netValueAt (valuation : (i : N) → V i → K → ℝ) (i : N) (k khat : K) : V i → ℝ :=
  fun v => netValue valuation i v k khat

/-- Prices carried by a message: `pᵢk = sup` over `Λᵢ⁻¹(m)` of `(uᵢk − uᵢk̂)`. -/
noncomputable def messagePrices (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) : N → K → ℝ :=
  fun i k => sSup (netValueAt valuation i k (P.outcome m) '' fibre P i m)

/-- The set whose supremum defines `messagePrices` is finite: the fibre is a subset of the
finite type `V i`. -/
theorem fibre_finite (P : HProtocol N K V M) (i : N) (m : M) :
    (fibre P i m).Finite :=
  Set.Finite.subset Set.finite_univ fun _ _ => Set.mem_univ _

/-- **The announced allocation is free to its own message** (heterogeneous): at
`k̂ = h(m)` the maximized quantity is `0` at every accepting type, so the message prices its
own allocation at `0`. This is the identity that makes obligation (2) read `Σᵢ pᵢₖ ≤ 0`. -/
theorem messagePrices_announced_eq_zero (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) (i : N) (v : V i)
    (hv : v ∈ fibre P i m) :
    messagePrices P valuation m i (P.outcome m) = 0 := by
  set s := netValueAt valuation i (P.outcome m) (P.outcome m) '' fibre P i m with hs
  have hzero : ∀ w : V i, netValueAt valuation i (P.outcome m) (P.outcome m) w = 0 :=
    fun _ => sub_self _
  have h0 : (0 : ℝ) ∈ s := ⟨v, hv, hzero v⟩
  have hle : ∀ x ∈ s, x = 0 := fun _ ⟨w, _, he⟩ => by rw [← he]; exact hzero w
  refine le_antisymm (csSup_le ⟨0, h0⟩ fun x hx => (hle x hx).le) (le_csSup ?_ h0)
  exact ((fibre_finite P i m).image _).bddAbove

/-- **Proposition 1, obligation (1)** (heterogeneous): the type actually playing the message
lies in his own fibre, so his net value at any allocation is at most the supremum the message
prices at that allocation. -/
theorem messagePrices_individual_optimal (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) (u : (i : N) → V i)
    (hm : m ∈ accepted P u) (i : N) (k' : K) :
    valuation i (u i) k' - messagePrices P valuation m i k' ≤
      valuation i (u i) (P.outcome m) - messagePrices P valuation m i (P.outcome m) := by
  rw [messagePrices_announced_eq_zero P valuation m i (u i) (hm i)]
  have hmem : netValue valuation i (u i) k' (P.outcome m)
      ∈ netValueAt valuation i k' (P.outcome m) '' fibre P i m :=
    Set.mem_image_of_mem _ (show u i ∈ fibre P i m from hm i)
  have hsup : netValue valuation i (u i) k' (P.outcome m) ≤ messagePrices P valuation m i k' :=
    le_csSup ((fibre_finite P i m).image _).bddAbove hmem
  simp only [netValue] at hsup ⊢
  linarith

/-- **A message's price is attained, not merely approached** (heterogeneous): on a finite type
space each agent's fibre has a type reaching the supremum. -/
theorem messagePrices_attained (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) (i : N) (k : K)
    (v : V i) (hv : v ∈ fibre P i m) :
    ∃ w ∈ fibre P i m,
      messagePrices P valuation m i k = netValue valuation i w k (P.outcome m) := by
  have hne : _root_.Set.Nonempty
      (netValueAt valuation i k (P.outcome m) '' fibre P i m) :=
    ⟨netValue valuation i v k (P.outcome m), v, hv, rfl⟩
  obtain ⟨w, hw, he⟩ := _root_.Set.Nonempty.csSup_mem hne
    ((fibre_finite P i m).image (netValueAt valuation i k (P.outcome m)))
  exact ⟨w, hw, he.symm⟩

/-- **Proposition 1, obligation (2)** (heterogeneous): the prices one message carries sum to at
most `0`, because the types that maximize them individually assemble into a profile (Privacy
Preservation) at which the announced allocation is efficient by hypothesis. -/
theorem sum_messagePrices_le_zero (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M)
    (hreal : ∀ (u : (i : N) → V i), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (hv : ∀ i : N, ∃ v, v ∈ fibre P i m) (k : K) :
    ∑ i : N, messagePrices P valuation m i k ≤ 0 := by
  have hatt : ∀ i : N, ∃ w ∈ fibre P i m,
      messagePrices P valuation m i k = netValue valuation i w k (P.outcome m) := by
    intro i; obtain ⟨v, hv⟩ := hv i; exact messagePrices_attained P valuation m i k v hv
  -- Each agent's maximizer is picked in his own fibre, then the picks are assembled into a
  -- profile by a lambda. This is the only use of choice, and it is `Classical.choice`.
  obtain ⟨w, hw⟩ : ∃ w : (i : N) → V i, ∀ i, w i ∈ fibre P i m ∧
      messagePrices P valuation m i k = netValue valuation i (w i) k (P.outcome m) :=
    ⟨fun i => Classical.choose (hatt i), fun i => Classical.choose_spec (hatt i)⟩
  have hacc : m ∈ accepted P w := fun i => (hw i).1
  have heff := hreal w hacc
  simp only [Efficient, profile] at heff
  have hmix : ∑ i : N, netValue valuation i (w i) k (P.outcome m) ≤ 0 := by
    simp only [netValue]
    rw [Finset.sum_sub_distrib, sub_nonpos]
    exact heff k
  calc ∑ i : N, messagePrices P valuation m i k
      = ∑ i : N, netValue valuation i (w i) k (P.outcome m) :=
          Finset.sum_congr rfl fun i _ => (hw i).2
    _ ≤ 0 := hmix

/-- **Proposition 1, the "only if" direction, heterogeneous.** If a protocol realizes the
efficient allocation rule, then the prices the paper's construction assigns to its messages make
it a price-equilibrium protocol. This is `Econ/Prices.prop1_onlyIf` with the shared type space
replaced by distinct per-agent type spaces; the two obligations come from the same two facts as
in the homogeneous case. -/
theorem prop1_onlyIf (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ)
    (hreal : ∀ (u : (i : N) → V i) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (u : (i : N) → V i) (m : M) (hm : m ∈ accepted P u) :
    PriceEquilibrium (profile valuation u) (messagePrices P valuation m) (P.outcome m) := by
  refine ⟨fun i k' => ?_, fun k' => ?_⟩
  · show valuation i (u i) k' - messagePrices P valuation m i k' ≤
      valuation i (u i) (P.outcome m) - messagePrices P valuation m i (P.outcome m)
    exact messagePrices_individual_optimal P valuation m u hm i k'
  · have hsum0 : ∑ i : N, messagePrices P valuation m i (P.outcome m) = 0 :=
      Finset.sum_eq_zero fun i _ =>
        messagePrices_announced_eq_zero P valuation m i (u i) (hm i)
    rw [hsum0]
    refine sum_messagePrices_le_zero P valuation m (fun w hw => hreal w m hw) ?_ k'
    exact fun i => ⟨u i, hm i⟩

/-! ## §4 A lower bound on efficient communication

Definition 3 (normalization) and its fooling set `U*`. -/

/-- **Definition 3's usable consequence, verbatim from the paper's prose (p. 203):** a
normalized state space cannot contain two distinct states between which each agent's utility
differs only by a constant. The quantitative Definition 3 (a sup-norm inequality) is a ⚠
reconstruction in `docs/citations.md` and is deliberately NOT encoded; this hypothesis carries
only what Lemma 1's proof consumes. It implies the type representation is faithful (no two
distinct types with the same utility function) and is strictly stronger — it also identifies
types whose utilities differ by a nonzero constant. The paper's setting satisfies it, where an
agent's type IS his utility function. -/
def NormalizedStates (valuation : (i : N) → V i → K → ℝ) : Prop :=
  ∀ u u' : (i : N) → V i,
    (∀ i : N, ∃ c : ℝ, ∀ k : K, valuation i (u' i) k - valuation i (u i) k = c) →
    u = u'

/-- The fooling set `U*` (p. 202): the states at which every allocation is efficient, i.e.
total surplus is constant across allocations. `F*(u) = K` in the paper's notation. -/
def star (valuation : (i : N) → V i → K → ℝ) : Set ((i : N) → V i) :=
  { u | ∀ k k' : K, ∑ i : N, valuation i (u i) k = ∑ i : N, valuation i (u i) k' }

/-- A termwise inequality of real functions whose sums are equal is termwise equality. -/
lemma eq_of_le_of_sum_eq {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, f i = ∑ i, g i) : ∀ i, f i = g i := by
  intro i
  have hnonneg : ∀ j, 0 ≤ g j - f j := fun j => sub_nonneg.mpr (hle j)
  have hsum0 : ∑ j, (g j - f j) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  have hi : g i - f i ≤ ∑ j, (g j - f j) :=
    Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hge : g i ≤ f i := by linarith
  exact le_antisymm (hle i) hge

/-- **Lemma 1's key step** (p. 203): if `(p, k̂)` is a price equilibrium at a state `s ∈ U*`,
then for each agent `i` the function `k ↦ uᵢk − pᵢk` is constant in `k`. The paper's "comparing
the two displays": inequality (1) gives `uᵢk − pᵢk ≤ uᵢk̂ − pᵢk̂`, while (2) together with `s ∈
U*` (constant surplus) gives the reverse inequality on the sums; equal sums of termwise-≤ terms
are termwise-equal. -/
lemma netPrice_const (valuation : (i : N) → V i → K → ℝ)
    (s : (i : N) → V i) (hs : s ∈ star valuation)
    (p : N → K → ℝ) (khat : K)
    (h1 : ∀ i k', profile valuation s i k' - p i k' ≤ profile valuation s i khat - p i khat)
    (h2 : ∀ k', ∑ i, p i k' ≤ ∑ i, p i khat) :
    ∀ i k, valuation i (s i) k - p i k = valuation i (s i) khat - p i khat := by
  intro i k
  have hle : ∀ j, valuation j (s j) k - p j k ≤ valuation j (s j) khat - p j khat :=
    fun j => by simpa [profile] using h1 j k
  have hsumle : ∑ j, (valuation j (s j) k - p j k) ≤ ∑ j, (valuation j (s j) khat - p j khat) :=
    Finset.sum_le_sum (fun j _ => hle j)
  have hsumge : ∑ j, (valuation j (s j) k - p j k) ≥ ∑ j, (valuation j (s j) khat - p j khat) := by
    calc ∑ j, (valuation j (s j) k - p j k)
        = ∑ j, valuation j (s j) k - ∑ j, p j k := by rw [Finset.sum_sub_distrib]
      _ = ∑ j, valuation j (s j) khat - ∑ j, p j k := by rw [hs k khat]
      _ ≥ ∑ j, valuation j (s j) khat - ∑ j, p j khat := by
            have := sub_le_sub_left (h2 k) (∑ j, valuation j (s j) khat)
            linarith
      _ = ∑ j, (valuation j (s j) khat - p j khat) := by rw [Finset.sum_sub_distrib]
  exact eq_of_le_of_sum_eq hle (le_antisymm hsumle hsumge) i

/-- **Lemma 1** (p. 203): in a normalized allocation problem, two distinct states of `U*` cannot
share supporting prices — their price-equilibrium sets are disjoint. If a single `(p, k̂)` were a
price equilibrium at both, `netPrice_const` would make each agent's utility difference
`u'ᵢk − uᵢk` constant in `k`, and `NormalizedStates` would force `u = u'`. -/
lemma lemma1 (valuation : (i : N) → V i → K → ℝ) (hNorm : NormalizedStates valuation)
    (u u' : (i : N) → V i) (hu : u ∈ star valuation) (hu' : u' ∈ star valuation)
    (hne : u ≠ u') :
    ¬ ∃ (p : N → K → ℝ) (khat : K),
      PriceEquilibrium (profile valuation u) p khat ∧
      PriceEquilibrium (profile valuation u') p khat := by
  rintro ⟨p, khat, hu_eq, hu'_eq⟩
  have hconst : ∀ i : N, ∃ c : ℝ, ∀ k : K, valuation i (u' i) k - valuation i (u i) k = c := by
    intro i
    refine ⟨valuation i (u' i) khat - valuation i (u i) khat, fun k => ?_⟩
    have e := netPrice_const valuation u hu p khat hu_eq.1 hu_eq.2 i k
    have e' := netPrice_const valuation u' hu' p khat hu'_eq.1 hu'_eq.2 i k
    linarith
  exact hne (hNorm u u' hconst)

/-! ## Proposition 2 (bit branch): distinct states force distinct messages -/

/-- **Proposition 2, injective selection** (p. 203): "Lemma 1 and Proposition 1 together imply
that the restriction of the message correspondence to `U*` has an injective selection." In a
normalized problem, any protocol that realizes the efficient allocation rule (and has
Existence) assigns to each state of `U*` an acceptable message, and distinct states of `U*`
must get distinct messages — for if they shared one, that message's extracted prices would be a
price equilibrium at both, contradicting Lemma 1. The protocol therefore "uses at least `|U*|`
distinct messages." -/
theorem prop2_injective_selection (valuation : (i : N) → V i → K → ℝ)
    (hNorm : NormalizedStates valuation)
    (P : HProtocol N K V M) (hex : hasExistence P)
    (hreal : ∀ (u : (i : N) → V i) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m)) :
    ∃ sel : { u // u ∈ star valuation } → M,
      (∀ x, sel x ∈ accepted P x.1) ∧ Function.Injective sel := by
  classical
  let sel : { u // u ∈ star valuation } → M := fun x => Classical.choose (hex x.1)
  refine ⟨sel, fun x => Classical.choose_spec (hex x.1), ?_⟩
  intro x y hseq
  by_contra hne
  have hselx : sel x ∈ accepted P x.1 := Classical.choose_spec (hex x.1)
  have hsely : sel y ∈ accepted P y.1 := Classical.choose_spec (hex y.1)
  have hselx_in_y : sel x ∈ accepted P y.1 := by rw [hseq]; exact hsely
  have hpe_x := prop1_onlyIf P valuation hreal x.1 (sel x) hselx
  have hpe_y := prop1_onlyIf P valuation hreal y.1 (sel x) hselx_in_y
  have hcommon : ∃ (p : N → K → ℝ) (khat : K),
      PriceEquilibrium (profile valuation x.1) p khat ∧
      PriceEquilibrium (profile valuation y.1) p khat :=
    ⟨messagePrices P valuation (sel x), P.outcome (sel x), hpe_x, hpe_y⟩
  exact lemma1 valuation hNorm x.1 y.1 x.2 y.2 (fun h => hne (Subtype.ext h)) hcommon

/-- **Proposition 2, cardinality form** (p. 203): for a finite message alphabet, an efficient
protocol in a normalized problem uses at least `|U*|` distinct messages, so the message space
has at least `|U*|` elements. Read information-theoretically, specifying a message takes at
least `log|U*|` bits: this is the paper's "any efficient protocol transmits at least `log|U*|`
bits" for the finite (bit) branch. The infinite (dimension) branch — "otherwise the dimension
of its message space is at least `dim U*`" — is a different statement and is NOT claimed here. -/
theorem prop2_card_bound [Fintype M] (valuation : (i : N) → V i → K → ℝ)
    (hNorm : NormalizedStates valuation)
    (P : HProtocol N K V M) (hex : hasExistence P)
    (hreal : ∀ (u : (i : N) → V i) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m)) :
    Nat.card { u // u ∈ star valuation } ≤ Nat.card M := by
  haveI : Fintype { u // u ∈ star valuation } := (Set.toFinite _).fintype
  obtain ⟨sel, _, hinj⟩ := prop2_injective_selection valuation hNorm P hex hreal
  have hcard : Fintype.card { u // u ∈ star valuation } ≤ Fintype.card M :=
    Fintype.card_le_of_injective sel hinj
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact hcard

end PriceBits

#print axioms PriceBits.eq_of_le_of_sum_eq
#print axioms PriceBits.fibre_finite
#print axioms PriceBits.messagePrices_announced_eq_zero
#print axioms PriceBits.messagePrices_individual_optimal
#print axioms PriceBits.messagePrices_attained
#print axioms PriceBits.sum_messagePrices_le_zero
#print axioms PriceBits.prop1_onlyIf
#print axioms PriceBits.netPrice_const
#print axioms PriceBits.lemma1
#print axioms PriceBits.prop2_injective_selection
#print axioms PriceBits.prop2_card_bound