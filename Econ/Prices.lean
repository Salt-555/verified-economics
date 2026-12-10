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

**Status of this file.** Proposition 1 is proved, both directions, as
`Prices.prop1`: the First Welfare direction
(`firstWelfare_of_priceEquilibrium`, `prop1_if`) and the price extraction
(`prop1_onlyIf`), twelve declarations with no `sorry`. Definition 2 (price
equilibrium) and the protocol machinery are transcribed. What the encoding does
and does not carry of Definition 1 is in "Scope actually encoded" below.

**What the theorem is for.** Proposition 1 says a protocol realizes the efficient
allocation rule **iff** its messages can be read as carrying supporting prices.
Read right to left it is the First Welfare Theorem — their words, p. 201: "The
'if' statement of the proposition is the First Welfare Theorem". Read left to
right it is the extraction: any decentralized procedure which reliably reaches
efficient allocations is internally a price system, whether or not anyone
intended it to be one. That left-to-right direction is the result.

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
  valuations; (iii) Lean's `sSup` of an unbounded-above set of reals is `0` by
  convention (machine-checked in review: `sSup (Set.range (fun n : ℕ => (n : ℝ))) = 0`),
  so a definition like `pᵢₖ = sup` over a fibre silently returns wrong prices
  unless boundedness is assumed somewhere. `Fintype V` is the cheapest place to
  assume it. Review established this is stronger than the proofs need: per-fibre
  finiteness, or boundedness plus attainment of the fibre supremum, suffices for
  every declaration in this file except `messagePrices_attained`, which is the
  only genuinely finitary step. Their §3 argument needs neither, because it works
  with suprema over a product rectangle.
* **One type space for all agents.** They write `U = U₁ × ⋯ × U_N ⊂ ℝ^{NK}` with
  possibly distinct `Uᵢ`; this file takes a single `V` with a single
  `valuation : V → K → ℝ`, which forces `U₁ = ⋯ = U_N`. Proposition 1 is
  indifferent to this. Their Corollary 1 is not — it quantifies "for each
  `u₁ ∈ U₁` there exists a dual `u₂ ∈ U₂`" and cannot be stated in this
  structure. Generalizing `V : Type` to `V : N → Type` is therefore the first
  task of the counting phase, not a refinement to do later if someone asks.

## Scope actually encoded

* **Privacy Preservation is built in.** `accept` is indexed by one agent's own
  type, so `Λ(u) = ⋂ᵢ Λᵢ(uᵢ)` holds by construction; it is never an assumption,
  and no lemma here can be said to "use" it. What it buys is the legality of
  mixing per-agent choices into one profile — see `sum_messagePrices_le_zero`.
* **Existence is a hypothesis, not a field.** `Protocol` carries only
  `accept` and `outcome`; `hasExistence P` (a message available at every
  profile) is their Definition 1's second clause and is assumed explicitly in
  `prop1`. Without it a protocol that accepts nothing at some profile
  satisfies both sides of the equivalence vacuously, which is harmless but is
  not what their theorem speaks about.
* **Dead messages.** `messagePrices` on a message no type accepts is `0`, by the
  `sSup ∅ = 0` convention. The paper leaves such prices undefined; nothing here
  reads them, because every obligation is demanded only at accepted messages.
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
**type**, and an outcome function.

`V` is their admissible class `Uᵢ ⊂ ℝ^K` — the set of possible types — presented
as a type with a map `valuation : V → K → ℝ` into valuations. A protocol state is
therefore a profile of TYPES, `u : N → V`, not a profile of arbitrary valuation
functions. This is the faithful reading and it matters: their `Λᵢ : Uᵢ ⇒ M` is a
correspondence on the type space, so the fibre over which the price construction
takes its supremum is automatically the whole set of types that accept the
message, and every state under consideration has its own `uᵢ` inside that fibre.
An earlier draft indexed acceptance by all of `K → ℝ`, which is a wider class than
theirs and made the target statement need a boundedness assumption they never
state. -/
structure Protocol (N K M V : Type) where
  /-- `Λᵢ(vᵢ)`: the messages agent `i` finds acceptable at his own type. -/
  accept : N → V → Set M
  /-- `h : M → K`, the allocation announced at each message. -/
  outcome : M → K

/-- The valuation profile that a type profile describes. -/
def profile (valuation : V → K → ℝ) (u : N → V) : N → K → ℝ :=
  fun i => valuation (u i)

/-- Their `Λ(u)`: the messages every agent accepts at the type profile `u`, i.e.
the intersection `⋂ᵢ Λᵢ(uᵢ)` written out. Careful reading this against the paper:
this is a set of MESSAGES at a profile. The fibre their price construction takes
its supremum over, `Λᵢ⁻¹(m)` — agent `i`'s TYPES that accept a fixed message — is
`fibre P i m` below. Privacy Preservation is already built into `Protocol`, so the
intersection needs no hypothesis. -/
def accepted {N K M V : Type} (P : Protocol N K M V) (u : N → V) : Set M :=
  { m | ∀ i : N, m ∈ P.accept i (u i) }

/-- Existence (Definition 1's first clause): every type profile has an acceptable
message. Assumed explicitly in `prop1` rather than stored in `Protocol`: without
it, a protocol that accepts nothing at some profile satisfies both sides of the
equivalence vacuously, and the paper's Theorem-style claims are only about
protocols where a message is always available. The proof of `prop1` does not
consume it. -/
def hasExistence {N K M V : Type} (P : Protocol N K M V) : Prop :=
  ∀ u : N → V, (accepted P u).Nonempty

/-- "Protocol realizes the efficient allocation rule" (Definition 1's final
display): the allocation announced at every acceptable message is efficient. -/
def realizesEfficient {N K M V : Type} [Fintype N] (P : Protocol N K M V)
    (valuation : V → K → ℝ) (u : N → V) : Prop :=
  ∀ m ∈ accepted P u, Efficient (profile valuation u) (P.outcome m)

/-- `Λᵢ⁻¹(m)`: agent `i`'s types that accept message `m`. -/
def fibre {N K M V : Type} (P : Protocol N K M V) (i : N) (m : M) : Set V :=
  { v | m ∈ P.accept i v }

/-- `uᵢk − uᵢk̂`: what agent `i`'s type is worth when allocation `k` is proposed,
measured against the allocation `k̂` the message announces. Their price
construction is a supremum of exactly this quantity. -/
def netValue (valuation : V → K → ℝ) (v : V) (k khat : K) : ℝ :=
  valuation v k - valuation v khat

/-- `netValue` with the value argument left open, so the price construction can be
written as an image `netValueAt valuation k k̂ '' Λᵢ⁻¹(m)` instead of a lambda.
(Lean 4.36 rejects an unparenthesized `·` placeholder in this position: "invalid
occurrence of `·` notation, it must be surrounded by parentheses".) -/
def netValueAt (valuation : V → K → ℝ) (k khat : K) : V → ℝ :=
  fun v => netValue valuation v k khat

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

/-- Prices carried by a message — the construction in the §3 proof of Prop 1,
verbatim in content: `pᵢk = sup` over `Λᵢ⁻¹(m)` of `(uᵢk − uᵢk̂)`, where `k̂` is the
allocation the message announces.

Written as `sSup` of an *image* of the fibre rather than a set comprehension
because every downstream lemma then runs on `Set.mem_image_of_mem`,
`Set.Finite.image` and `Set.Nonempty.csSup_mem` without set-theoretic plumbing.
`Finset.sup` does not work here in this pin (it needs an `OrderBot` on `ℝ`, and
`ℝ` has none). On a finite nonempty fibre `sSup` is the attained maximum, which is
what makes the two obligations below go through. -/
noncomputable def messagePrices {N K M V : Type} (P : Protocol N K M V)
    (valuation : V → K → ℝ) (m : M) : N → K → ℝ :=
  fun i k => sSup (netValueAt valuation k (P.outcome m) '' fibre P i m)

variable {V : Type} [Fintype V]

/-- The set whose supremum defines `messagePrices` is finite, its fibre being a
subset of the finite type `V`. -/
theorem fibre_finite {N K M V : Type} [Fintype V] (P : Protocol N K M V) (i : N) (m : M) :
    (fibre P i m).Finite :=
  Set.Finite.subset Set.finite_univ fun _ _ => Set.mem_univ _

/-- **The announced allocation is free to its own message.** At `k̂ = h(m)` the
quantity being maximized is `uᵢk̂ − uᵢk̂ = 0` at every accepting type, so the price
the message carries for its own allocation is `0`. This is the identity that makes
obligation (2) read `Σᵢ pᵢₖ ≤ 0` against `Σᵢ pᵢₖ̂ = 0`. -/
theorem messagePrices_announced_eq_zero {N K M V : Type} [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M) (i : N) (v : V)
    (hv : v ∈ fibre P i m) :
    messagePrices P valuation m i (P.outcome m) = 0 := by
  set s := netValueAt valuation (P.outcome m) (P.outcome m) '' fibre P i m with hs
  have hzero : ∀ w : V, netValueAt valuation (P.outcome m) (P.outcome m) w = 0 :=
    fun _ => sub_self _
  have h0 : (0 : ℝ) ∈ s := ⟨v, hv, hzero v⟩
  have hle : ∀ x ∈ s, x = 0 := fun _ ⟨w, _, he⟩ => by rw [← he]; exact hzero w
  refine le_antisymm (csSup_le ⟨0, h0⟩ fun x hx => (hle x hx).le) (le_csSup ?_ h0)
  exact ((fibre_finite P i m).image _).bddAbove

/-- **Proposition 1, obligation (1)** — the paper's "by construction". The type
actually playing the message lies in his own fibre, so his net value at any
allocation `k'` is at most the supremum the message prices at `k'`; subtracting
that supremum is what leaves net value at `k̂`. -/
theorem messagePrices_individual_optimal {N K M V : Type} [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M) (u : N → V)
    (hm : m ∈ accepted P u) (i : N) (k' : K) :
    valuation (u i) k' - messagePrices P valuation m i k' ≤
      valuation (u i) (P.outcome m) - messagePrices P valuation m i (P.outcome m) := by
  rw [messagePrices_announced_eq_zero P valuation m i (u i) (hm i)]
  have hmem : netValue valuation (u i) k' (P.outcome m)
      ∈ netValueAt valuation k' (P.outcome m) '' fibre P i m :=
    Set.mem_image_of_mem _ (show u i ∈ fibre P i m from hm i)
  have hsup : netValue valuation (u i) k' (P.outcome m) ≤ messagePrices P valuation m i k' :=
    le_csSup ((fibre_finite P i m).image _).bddAbove hmem
  simp only [netValue] at hsup ⊢
  linarith

/-- **A message's price is attained, not merely approached.** On a finite type
space each agent's fibre has a type reaching the supremum. -/
theorem messagePrices_attained {N K M V : Type} [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M) (i : N) (k : K)
    (v : V) (hv : v ∈ fibre P i m) :
    ∃ w ∈ fibre P i m,
      messagePrices P valuation m i k = netValue valuation w k (P.outcome m) := by
  have hne : _root_.Set.Nonempty
      (netValueAt valuation k (P.outcome m) '' fibre P i m) :=
    ⟨netValue valuation v k (P.outcome m), v, hv, rfl⟩
  obtain ⟨w, hw, he⟩ := _root_.Set.Nonempty.csSup_mem hne
    ((fibre_finite P i m).image (netValueAt valuation k (P.outcome m)))
  exact ⟨w, hw, he.symm⟩

/-- **Proposition 1, obligation (2)**, in the form the paper's inequality needs:
for every alternative allocation, the prices one message carries sum to at most
`0`, because the types who maximize them individually can be assembled into a
profile at which the announced allocation is efficient by hypothesis.

This assembly step is what their Privacy Preservation licenses: `Λ(u) = ⋂ᵢ Λᵢ(uᵢ)`,
i.e. a message's fibre being a product of per-agent fibres. Honest accounting of
where the work sits in THIS encoding — Privacy Preservation is definitional here
(`accept` is indexed by one agent's own type), so no line below consumes it by
deduction. The two steps carrying content are the attainment of each agent's
fibre supremum (`messagePrices_attained`, the genuinely finitary step) and
efficiency at the assembled profile. Had `Λ` been primitive with factorization as
a hypothesis, this lemma would have needed that hypothesis; in this encoding it
cannot. Review confirmed the efficiency hypothesis is load-bearing: dropping it
leaves an unconstrained real inequality, and a one-agent accept-everything
protocol announcing the worse allocation falsifies the conclusion.

In the finite case their supremum-over-a-rectangle argument and this "suprema are
attained, so mix the maximizers" argument are the same move seen from two sides. -/
theorem sum_messagePrices_le_zero {N K M V : Type} [Fintype N] [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M)
    (hreal : ∀ (u : N → V), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (hv : ∀ i : N, ∃ v, v ∈ fibre P i m) (k : K) :
    ∑ i : N, messagePrices P valuation m i k ≤ 0 := by
  have hatt : ∀ i : N, ∃ w ∈ fibre P i m,
      messagePrices P valuation m i k = netValue valuation w k (P.outcome m) := by
    intro i; obtain ⟨v, hv⟩ := hv i; exact messagePrices_attained P valuation m i k v hv
  -- Each agent's maximizer is picked in his own fibre, then the picks are
  -- assembled into a profile by a lambda. This is the only use of choice in the
  -- file, and it is `Classical.choice`, already in the allowed axiom set.
  obtain ⟨w, hw⟩ : ∃ w : N → V, ∀ i, w i ∈ fibre P i m ∧
      messagePrices P valuation m i k = netValue valuation (w i) k (P.outcome m) :=
    ⟨fun i => Classical.choose (hatt i), fun i => Classical.choose_spec (hatt i)⟩
  have hacc : m ∈ accepted P w := fun i => (hw i).1
  have heff := hreal w hacc
  simp only [Efficient, profile] at heff
  have hmix : ∑ i : N, netValue valuation (w i) k (P.outcome m) ≤ 0 := by
    simp only [netValue]
    rw [Finset.sum_sub_distrib, sub_nonpos]
    exact heff k
  calc ∑ i : N, messagePrices P valuation m i k
      = ∑ i : N, netValue valuation (w i) k (P.outcome m) :=
          Finset.sum_congr rfl fun i _ => (hw i).2
    _ ≤ 0 := hmix

/-- **Proposition 1, the "only if" direction** (Nisan–Segal 2006, §3, p. 200), for
finite type spaces. If a protocol realizes the efficient allocation rule, then the
prices the paper's own construction assigns to its messages make it a
price-equilibrium protocol: the announced allocation is each agent's favorite at
his message's prices, and it maximizes the designer's revenue.

The two obligations really do come from two different facts, which is the reason
this is a theorem and not a definitional unfold. Obligation (1) is one-sided and
needs nothing but the definition of a supremum plus the message's own type being
in its fibre. Obligation (2) is the only place efficiency is used, and the only
place the product structure of a message's fibre is used: the per-agent maximizers
have to be mixable into a single profile, which is what their Privacy Preservation
is for. -/
theorem prop1_onlyIf {N K M V : Type} [Fintype N] [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ)
    (hreal : ∀ (u : N → V) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (u : N → V) (m : M) (hm : m ∈ accepted P u) :
    PriceEquilibrium (profile valuation u) (messagePrices P valuation m) (P.outcome m) := by
  refine ⟨fun i k' => ?_, fun k' => ?_⟩
  · show valuation (u i) k' - messagePrices P valuation m i k' ≤
      valuation (u i) (P.outcome m) - messagePrices P valuation m i (P.outcome m)
    exact messagePrices_individual_optimal P valuation m u hm i k'
  · have hsum0 : ∑ i : N, messagePrices P valuation m i (P.outcome m) = 0 :=
      Finset.sum_eq_zero fun i _ =>
        messagePrices_announced_eq_zero P valuation m i (u i) (hm i)
    rw [hsum0]
    refine sum_messagePrices_le_zero P valuation m (fun w hw => hreal w m hw) ?_ k'
    exact fun i => ⟨u i, hm i⟩

/-- **Proposition 1, the "if" direction**, in protocol form: a protocol whose
messages carry prices turning it into a price-equilibrium protocol realizes the
efficient allocation rule. This is the First Welfare Theorem applied message by
message, and it uses nothing about the message space. -/
theorem prop1_if {N K M V : Type} [Fintype N]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (p : M → N → K → ℝ)
    (h : ∀ (u : N → V) (m : M), m ∈ accepted P u →
        PriceEquilibrium (profile valuation u) (p m) (P.outcome m))
    (u : N → V) : realizesEfficient P valuation u :=
  fun m hm => firstWelfare_of_priceEquilibrium (profile valuation u) (p m) (P.outcome m)
    (h u m hm).1 (h u m hm).2

/-- **Proposition 1** (Nisan & Segal 2006, §3, p. 200), for finite type spaces,
both directions.

Their sentence, verbatim: "Communication protocol Γ = ⟨M, 𝓜, h⟩ realizes the
efficient allocation rule F* **if and only if** there exists an assignment
p : M → ℝ^{NK} of prices to messages such that protocol ⟨M, 𝓜, (p, h)⟩ realizes the
price equilibrium correspondence E."

Read right-to-left this is the First Welfare Theorem, verbatim from p. 201: "The
'if' statement of the proposition is the First Welfare Theorem." Read
left-to-right it says that any decentralized procedure which reliably reaches
efficient allocations is internally a price system: the prices are not assumed,
they are extracted from the messages as suprema over what each message is
acceptable at. That second direction is the result.

Differences from their statement, each one disclosed: `[Fintype V]` (§3 of theirs
is finiteness-agnostic — see the design decisions above); one type space shared by
all agents, where they allow distinct `Uᵢ`; `hex` standing in for their standing
assumption that a protocol has Existence, which the proof below does not consume
but which fixes the model class the theorem is about; and `p` curried as
`M → N → K → ℝ` instead of `M → ℝ^{NK}`, the same object. -/
theorem prop1 {N K M V : Type} [Fintype N] [Fintype V] (P : Protocol N K M V)
    (valuation : V → K → ℝ) (hex : hasExistence P) :
    (∀ u : N → V, realizesEfficient P valuation u) ↔
      ∃ (p : M → N → K → ℝ), ∀ (u : N → V) (m : M), m ∈ accepted P u →
        PriceEquilibrium (profile valuation u) (p m) (P.outcome m) :=
  Iff.intro
    (fun h => ⟨messagePrices P valuation,
      fun u m hm => prop1_onlyIf P valuation (fun w k hk => h w k hk) u m hm⟩)
    (fun h => by obtain ⟨p, hp⟩ := h; exact prop1_if P valuation p hp)

/-! ## The class is inhabited: direct revelation

A characterization of an empty class is worth nothing, so here is the standard
witness that the left side of `prop1` has instances — machine-checked, not
described. Everybody declares the whole profile; an agent accepts a declaration
exactly when it reports his own type truthfully; the designer announces an
efficient allocation for whatever is declared. Truthful declaration is therefore
always acceptable, which is Existence, and the announced allocation is efficient
by the way the outcome was chosen, which is the left side. -/

/-- An allocation maximizing reported total surplus at a declared profile: any
maximizer, chosen classically. -/
noncomputable def efficientOutcome [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) (u : N → V) : K :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset K)
    (fun k => ∑ i : N, valuation (u i) k) Finset.univ_nonempty)

/-- **The direct-revelation protocol.** Messages are declarations `N → V`; agent
`i`'s acceptance set at type `v` is the set of declarations reporting `v`. -/
noncomputable def directRevelation [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) : Protocol N K (N → V) V where
  accept := fun i v => { m | m i = v }
  outcome := fun d => efficientOutcome valuation d

/-- Existence holds: declare the truth. -/
theorem directRevelation_hasExistence [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) :
    hasExistence (P := directRevelation (N := N) (K := K) (V := V) valuation) := by
  intro u
  refine ⟨u, ?_⟩
  intro i
  rfl

/-- The left side of Proposition 1 holds for it. -/
theorem directRevelation_realizes [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) (u : N → V) :
    realizesEfficient (directRevelation valuation) valuation u := by
  intro m hm
  have hm' : ∀ i : N, m i = u i := fun i => hm i
  have hmax : ∀ k' : K, ∑ i : N, valuation (m i) k' ≤
      ∑ i : N, valuation (m i) (efficientOutcome valuation m) :=
    fun k' => ((Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset K)
      (fun k => ∑ i : N, valuation (m i) k) Finset.univ_nonempty))).2 k' (Finset.mem_univ k')
  show Efficient (profile valuation u) (efficientOutcome valuation m)
  intro k'
  simp only [profile]
  have hsum (x : K) : ∑ i : N, valuation (u i) x = ∑ i : N, valuation (m i) x :=
    Finset.sum_congr rfl fun i _ => congrArg (fun v => valuation v x) (hm' i).symm
  rw [hsum k', hsum (efficientOutcome valuation m)]
  exact hmax k'

/-- Proposition 1 applies: supporting prices exist for direct revelation, and
they are the extracted `messagePrices`. -/
theorem exists_prices_directRevelation [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) :
    ∃ (p : (N → V) → N → K → ℝ), ∀ (u : N → V) (m : N → V),
        m ∈ accepted (directRevelation valuation) u →
          PriceEquilibrium (profile valuation u) (p m)
            ((directRevelation valuation).outcome m) :=
  (prop1 (directRevelation valuation) valuation
    (directRevelation_hasExistence valuation)).1 (directRevelation_realizes valuation)

end Prices

#print axioms Prices.firstWelfare_of_priceEquilibrium
#print axioms Prices.fibre_finite
#print axioms Prices.messagePrices_announced_eq_zero
#print axioms Prices.messagePrices_individual_optimal
#print axioms Prices.messagePrices_attained
#print axioms Prices.sum_messagePrices_le_zero
#print axioms Prices.prop1_onlyIf
#print axioms Prices.prop1_if
#print axioms Prices.prop1
#print axioms Prices.directRevelation_hasExistence
#print axioms Prices.directRevelation_realizes
#print axioms Prices.exists_prices_directRevelation
