/-
Nisan–Segal 2006, "The communication requirements of efficient allocations and
supporting prices", J. Econ. Theory 129 (2006) 192–224, §2–§3.

SPIKE, not corpus. Its purpose is to test one thing: whether their Definition 1,
Definition 2 and Proposition 1 can be stated in Lean without inventing definitions
the paper does not give. Transcriptions are labelled with the section they come
from. Read directly from the author PDF (web.stanford.edu/~isegal/prices.pdf),
opened 2026-12-02; the full text is cached at
~/.hermes/cache/web/web.stanford.edu-78fb8d580c.md.

STATUS of this spike, stated honestly:
  GREEN   PriceEquilibrium (Def 2), Efficient (§2.1 F*)
  GREEN   firstWelfare_of_priceEquilibrium  = the "if" direction of Prop 1, i.e.
          the First Welfare Theorem, for personalised nonlinear prices
  GREEN   Protocol / accepted / realizesEfficient (Def 1, Existence and Privacy
          Preservation both built in)
  DEFINED, NOT PROVEN  messagePrices (their pᵢk construction) and prop1OnlyIf,
          the "only if" direction of Prop 1, stated as a Prop-valued target with
          no proof. That is the substantive part and it is the next task.
  REJECTED BY THE KERNEL, DELIBERATELY: an earlier draft "proved" a degenerate
          instance of the target with `trivial`; the kernel refused it, which is
          the correct outcome and the reason placeholders are stated, not proved.

Design decision recorded up front: agent and valuation types are FINITE. Reasons:
(i) the lower bounds this feeds are COUNTING statements about message spaces, so
finiteness is the intended setting rather than a weakening of the target theorem;
(ii) the paper's own §5 discretisation reduces approximation questions to
finite-grid valuations; (iii) Lean's `sSup` of an unbounded set of reals is 0 by
convention, so a general-type version of their price construction
p_ik = sup over the fibre would need boundedness hypotheses the paper never
states. The First Welfare Theorem direction needs no finiteness at all, and is
stated without it.
-/
import Mathlib

open BigOperators Finset

/-! ## §2.1 The allocation problem

`K` = set of allocations, `N` = agents. A valuation assigns a real value to every
allocation, hence `K → ℝ`. The paper takes the admissible class `Uᵢ ⊂ ℝ^K` as
given; here it is a finite type `V` mapped into `K → ℝ` by `valuation`. -/

variable {K : Type} {N : Type} [Fintype N]

/-- The efficient allocation rule `F*` of §2.1: `Arg max_k Σᵢ uᵢk`. -/
def Efficient (u : N → K → ℝ) (k : K) : Prop :=
  ∀ k' : K, ∑ i : N, u i k' ≤ ∑ i : N, u i k

/-! ## §3 Definition 2. Price equilibrium

A pair `(p, k)`, with `k` the proposed allocation and `p` a list of PERSONALIZED
prices, is a price equilibrium in state `u` when

* (1) `uᵢk' − pᵢk' ≤ uᵢk − pᵢk` for all `i, k'`: each agent's assigned allocation
  maximises his utility net of his own announced prices;
* (2) `Σᵢ pᵢk' ≤ Σᵢ pᵢk` for all `k'`: the proposed allocation maximises the
  designer's revenue at the announced prices.

Prices carry an agent index AND an allocation index, i.e. personalised and
nonlinear. Collapsing that to one price per good would be a different, weaker
theorem, and it is precisely the assumption the paper exists to deny. -/

/-- Definition 2, eqs. (1) and (2). -/
def PriceEquilibrium (u : N → K → ℝ) (p : N → K → ℝ) (k : K) : Prop :=
  (∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k) ∧
    (∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k)

/-- **First Welfare Theorem** — the "if" statement of Proposition 1, and the
direction the paper proves by "adding up, for any given allocation k′,
inequalities (1) for i ∈ N and inequality (2)".

No finiteness on `K` is used. Note what this is NOT saying: it is not "markets
work", it is a conditional — IF a personalised price equilibrium supporting `k`
exists in state `u`, THEN `k` maximises total surplus. The content is in the
converse, below. -/
theorem firstWelfare_of_priceEquilibrium
    (u : N → K → ℝ) (p : N → K → ℝ) (k : K)
    (h1 : ∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k)
    (h2 : ∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k) :
    Efficient u k := by
  intro k'
  have hsum : ∑ i : N, (u i k' - p i k') ≤ ∑ i : N, (u i k - p i k) :=
    sum_le_sum fun i _ => h1 i k'
  rw [sum_sub_distrib, sum_sub_distrib] at hsum
  linarith [h2 k']

/-! ## §2.2 Definition 1. Nondeterministic communication protocols

Their definition is a triple `(M, Λ, h)` with

* **Existence**: `Λ(u) ≠ ∅` for all `u`;
* **Privacy Preservation**: `Λ(u) = ⋂ᵢ Λᵢ(uᵢ)` — the acceptance set factors
  agent-by-agent, because an agent accepts or rejects without seeing others'
  types.

Rather than postulating `Λ` and then requiring the factorisation, the
factorisation is taken as primitive here: the only data is each agent's own
acceptance set `accept i (vᵢ) : Set M`. That IS Privacy Preservation, by
construction rather than by axiom, which is the stronger way to hold it. Their
`Λ(u)` is then `accepted P u` below, and their "realizes" is
`realizesEfficient`. -/

/-- Definition 1's message game, in the paper's own simplified nondeterministic
form: a message set, per-agent acceptance depending only on that agent's own
type, and an outcome function. -/
structure Protocol (N K M : Type) where
  /-- `Λᵢ(vᵢ)`: the messages agent `i` finds acceptable at his own type. -/
  accept : N → (K → ℝ) → Set M
  /-- `h : M → K`, the allocation announced at each message. -/
  outcome : M → K

/-- The event `Λ⁻¹(m)`: the states at which every agent accepts `m`. Privacy
Preservation is already built into `Protocol`, so this is just the intersection
`⋂ᵢ Λᵢ(uᵢ)` written out. -/
def accepted {N K M : Type} (P : Protocol N K M) (u : N → K → ℝ) : Set M :=
  { m | ∀ i : N, m ∈ P.accept i (u i) }

/-- Existence (Definition 1). -/
def hasExistence {N K M : Type} (P : Protocol N K M) (u : N → K → ℝ) : Prop :=
  (accepted P u).Nonempty

/-- "Protocol realizes the efficient allocation rule" (Definition 1's final
display): the allocation announced at every acceptable message is efficient. -/
def realizesEfficient {N K M : Type} [Fintype N] (P : Protocol N K M) (u : N → K → ℝ) : Prop :=
  ∀ m ∈ accepted P u, Efficient u (P.outcome m)

/-! ## The price construction of Proposition 1's "only if" direction

Their formula, verbatim: for each message `m`, with `k̂ = h(m)`,
`pᵢk = sup over uᵢ ∈ Λᵢ⁻¹(m) of (uᵢk − uᵢk̂)`.

The proof then has exactly two obligations, matching their two paragraphs: (1)
holds by construction, and (2) holds because `Λ⁻¹(m)` is a RECTANGLE (their use of
privacy preservation) and because `k̂ ∈ F*(u)` at every state in the fibre. The
rectangle step is the whole job: `Σᵢ sSup Aᵢ = sSup Σᵢ` over a product, which for a
finite `V` should come from `Set.Finite` plus `ciSup` machinery. -/

/-- Prices carried by a message — the construction in the §3 proof of Prop 1:
`pᵢk = sup` over the valuations of `i` that accept `m`, of `(vᵢk − vᵢ k̂)`.

The admissible class is a finite type `V` mapped into `K → ℝ` by `valuation`
(earlier draft used a `Finset` and a `Finset.sup`, which the kernel refused:
`Finset.sup` on `ℝ` needs an `OrderBot`, and `ℝ` has none). Written as a `sSup`
of the image set instead, which needs no decidability and no bottom element; on a
finite image `sSup` agrees with the ordinary sup, and mathlib's convention
`sSup ∅ = 0` covers an empty fibre. -/
noncomputable def messagePrices {N K M V : Type} (P : Protocol N K M) (valuation : V → K → ℝ)
    (m : M) : N → K → ℝ :=
  fun i k => sSup { x | ∃ v : V, m ∈ P.accept i (valuation v) ∧
    x = valuation v k - valuation v (P.outcome m) }

/-- THE TARGET, stated, not proved. For a message `m`, the prices it carries
(`messagePrices`) support the announced allocation at every state in `m`'s fibre.
Their sentence being transcribed: "for each m ∈ M, let k̂ = h(m), and let
pᵢk = sup_{uᵢ ∈ Λᵢ⁻¹(m)} (uᵢk − uᵢk̂). By construction (p, k̂) satisfies (1) for each
u ∈ Λ⁻¹(m). At the same time, for all k ∈ K we can write [Σᵢ sup = sup Σᵢ, using
privacy preservation (the fibre is a product) and the fact that k̂ ∈ F*(u) for each
u ∈ Λ⁻¹(m)] ≥ 0. Thus (p, k̂) also satisfies (2)."

Stated as a `Prop`-valued definition on purpose: a `theorem` here would need a
`sorry`, and a file full of sorries is how a corpus starts lying. When this
becomes a theorem the `sorry` goes in the corpus under the gate, where the
self-test proves the gate would catch it. -/
def prop1OnlyIf (N K M V : Type) [Fintype N] (P : Protocol N K M)
    (valuation : V → K → ℝ) : Prop :=
  ∀ (u : N → K → ℝ) (m : M), m ∈ accepted P u →
    PriceEquilibrium u (messagePrices P valuation m) (P.outcome m)

#print axioms firstWelfare_of_priceEquilibrium
