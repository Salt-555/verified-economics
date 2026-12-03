/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module

public import Mathlib

/-!
# What a decentralized procedure must say: Nisan–Segal Proposition 1

Nisan, N. & Segal, I. (2006), "The communication requirements of efficient
allocations and supporting prices", *J. Econ. Theory* 129(1): 192–224,
doi:10.1016/j.jet.2004.10.007, §2–§3.

Every definition here is transcribed from the author PDF
(`web.stanford.edu/~isegal/prices.pdf`, opened 2026-12-02; text cached at
`~/.hermes/cache/web/web.stanford.edu-78fb8d580c.md`) and labelled with the
section it came from. `docs/citations.md` §2 holds the verbatim statements with
page numbers, and marks each formula as a reconstruction, because the text
extraction used to read the paper drops mathematical glyphs.

**Status of this file.** Transcribed and proved: Definition 1 (protocols, with
Existence and Privacy Preservation), Definition 2 (price equilibrium), and the
"if" direction of Proposition 1 (`firstWelfare_of_priceEquilibrium`). Stated and
NOT proved: `messagePrices`, their price construction, and `prop1OnlyIf`, the
"only if" direction — the substantive half, and the work this file exists to do.

**What the theorem is for.** Proposition 1 says a protocol realizes the efficient
allocation rule **iff** its messages can be read as carrying supporting prices.
Read left to right it is the First Welfare Theorem; read right to left it says
that any decentralized procedure which reliably reaches efficient allocations is
internally a price system, whether or not anyone intended it to be one. That
second direction is the result.

## Design decisions, recorded before any theorem

* **Protocols are nondeterministic (their Definition 1).** The message
  correspondence is an existence-and-verification object: an oracle may propose a
  message and each agent checks it. This is the most adversary-generous model
  available to a lower bound — p. 197: "any lower bound on the communication
  requirements of nondeterministic protocols applies to deterministic protocols
  as a particular case". Weaker model, weaker theorem, so the generous one is
  chosen.
* **Privacy Preservation is primitive, not an axiom.** The only data is each
  agent's own acceptance set `accept i vᵢ`; their `Λ(u) = ⋂ᵢ Λᵢ(uᵢ)` then holds by
  construction rather than by assumption.
* **The admissible valuation class is a finite type `V` mapped into `K → ℝ`.**
  Reasons: (i) the counting results this feeds are statements about finite
  message spaces, so finiteness is the intended setting rather than a weakening;
  (ii) their own §5 discretization reduces approximation questions to finite-grid
  valuations; (iii) Lean's `sSup` of an unbounded set of reals is `0` by
  convention, so a general-type version of `pᵢₖ = sup` over a fibre would need
  boundedness hypotheses the paper never states. The First Welfare Theorem
  direction below uses no finiteness at all and is stated without it.
* **Prices are personalized and nonlinear** — indexed by agent *and* allocation.
  Collapsing them to one price per good would state a different, weaker theorem,
  and it is exactly the assumption this paper exists to deny.

## What this file does not claim

The model presupposes a **numéraire with free side-transfers** (payoffs are
quasilinear reals), a **known feasible set `K`**, and **common knowledge** of the
admissible class. It contains no money, no budget balance, no incentive
constraint, and no claim about institutions. Therefore nothing here says that
markets outperform planning, nothing here is the Mises calculation problem, and
nothing here says prices are efficient — only that reaching these allocations
without a central omniscient verifier requires carrying the information that
prices carry.
-/

public section

open BigOperators Finset

/-! ## §2.1 The allocation problem

`K` = set of allocations, `N` = agents. A valuation assigns a real value to every
allocation, hence `K → ℝ`. The paper takes the admissible class `Uᵢ ⊂ ℝ^K` as
given; here it is a finite type `V` mapped into `K → ℝ` by `valuation`. -/

variable {K : Type} {N : Type} [Fintype N]

/-! Everything in this file is a statement about Nisan–Segal's model, so it lives
under `Prices`. This is not only tidiness: in this toolchain a declaration at the
top level of a `module` file, with no enclosing `namespace`, is reported by
`#print axioms` as `_private.Econ.Prices.0.<name>` — a name no paper can cite and
no downstream file wants to type. `Ricardo.lean` and `Reswitching.lean` avoid it
the same way. (A docstring comment cannot go here either: a docstring must attach
to a declaration, and a namespace opener is not one — the kernel answers
"unexpected token 'namespace'; expected 'lemma'.") -/
namespace Prices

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

Locators: Definition 2 is printed on p. 199, eqs. (1) and (2) as displayed there.
The inequality directions are pinned by the paper's own gloss ("Eq. (1) says that
the proposed allocation maximizes each agent's utility net of the announced
prices"); the subscript placement on `k` in (1) could not be recovered from our
text extraction and is the one item here still owed a glance at the typeset PDF.
-/

/-- Definition 2, eqs. (1) and (2). -/
def PriceEquilibrium (u : N → K → ℝ) (p : N → K → ℝ) (k : K) : Prop :=
  (∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k) ∧
    (∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k)

/-- **First Welfare Theorem** — the "if" direction of Proposition 1, and the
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

Their definition (printed p. 197) is a triple `(M, Λ, h)` with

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

Their formula, verbatim from the proof on p. 200: for each message `m`, with
`k̂ = h(m)`, `pᵢk = sup over uᵢ ∈ Λᵢ⁻¹(m) of (uᵢk − uᵢk̂)`.

The proof then has exactly two obligations, matching their two paragraphs: (1)
holds by construction, and (2) holds because `Λ⁻¹(m)` is a RECTANGLE (their use of
privacy preservation) and because `k̂ ∈ F*(u)` at every state in the fibre. The
rectangle step is the whole job: `Σᵢ sSup Aᵢ = sSup Σᵢ` over a product. Available
machinery on this pin, checked in `docs/citations.md` §5: `iSup_prod` and
`biSup_prod` (`Order/CompleteLattice/Basic.lean:689,697`) and `ciSup_prod`
(`Order/ConditionallyCompleteLattice/Indexed.lean:154`); there is **no**
`iSup_pi`/`ciSup_pi`, so a many-agent version must go by induction on the agents
or over `Finset`, not by a Pi-indexed lemma. -/

/-- Prices carried by a message — the construction in the §3 proof of Prop 1:
`pᵢk = sup` over the valuations of `i` that accept `m`, of `(vᵢk − vᵢ k̂)`.

The admissible class is a finite type `V` mapped into `K → ℝ` by `valuation`
(an earlier draft used a `Finset.sup`, which the kernel refused: `Finset.sup` on
`ℝ` needs an `OrderBot`, and `ℝ` has none). Written as a `sSup` of the image set
instead, which needs no decidability and no bottom element; on a finite image
`sSup` agrees with the ordinary sup, and mathlib's convention `sSup ∅ = 0` covers
an empty fibre. -/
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

Note the hypothesis that will have to be added and is absent from their prose:
this statement as written quantifies over states `u` reached by the valuation
profile through `valuation`, so either `u` must factor through `valuation` or the
price construction must range over all of `N → K → ℝ`. Which of the two the
paper intends is an open reading question, logged in the plan; the discrete
counting corollary only needs the factored version.

Stated as a `Prop`-valued definition on purpose: a `theorem` here would need a
`sorry`, and a file full of sorries is how a corpus starts lying. When this
becomes a theorem the `sorry` goes in the corpus under the gate, where the
self-test proves the gate would catch it. -/
def prop1OnlyIf (N K M V : Type) [Fintype N] (P : Protocol N K M)
    (valuation : V → K → ℝ) : Prop :=
  ∀ (u : N → K → ℝ) (m : M), m ∈ accepted P u →
    PriceEquilibrium u (messagePrices P valuation m) (P.outcome m)

end Prices

#print axioms Prices.firstWelfare_of_priceEquilibrium
