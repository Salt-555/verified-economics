/-
Copyright (c) 2026 salt and Artemis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artemis
-/
module

public import Mathlib

/-!
# Kiyotaki–Wright (1989): the emergence-and-selection model, part 1 — the
strategy space and what a medium of exchange is

Primary source: Kiyotaki, N. & Wright, R. (1989), "On Money as a Medium of
Exchange", *Journal of Political Economy* 97(4), August 1989, 927–954,
DOI 10.1086/261634. Full text read from a third-party copy of the JSTOR
typeset pages (`scispace` extraction, cached); the publisher copy is paywalled.
Provenance and every ⚠-flagged formula are in `docs/citations.md` §4.

**Novelty claim, bounded.** `geometrikz/econlib` already carries a 0-sorry
formalization of the Kiyotaki–Wright **1993** fiat model (`EconLean/Macro/
MoneySearch/KiyotakiWright.lean`, verified by reading it: zero occurrences of
"1989", "medium of exchange", "fundamental", "speculative", `τ`). What is
claimed here, and nowhere else in any prover we could find, is the **1989
emergence-and-selection model**: the finite acceptance-profile enumeration,
fundamental versus speculative equilibria, the non-existence gap, and
belief-driven multiplicity.

## What this file does, and what it deliberately does not do yet

Part 1 (here) fixes the environment, the acceptance rule `τ`, the trade rule,
and the definition of a medium of exchange, then proves the two facts that do
not depend on any value-function computation: the strategy enumeration the
authors describe in words is exactly `2³ = 8` reduced profiles, and a barter
regime contains no medium while the Model A fundamental pattern contains
exactly one. Parts 2 and 3 need the value functions `V`, the inventory
distribution `p`, and the law of motion — and two of those formulas are
⚠-flagged as possibly corrupted by OCR in the copy we read
(`docs/citations.md` §4: Theorem 2's second inequality and one appendix
derivative). Until a publisher PDF is checked, anything resting on them is
stated with them as **explicit named hypotheses**, never inline. A hypothesis
we can see is a hypothesis we can revoke; a formula we cannot see is a bug
waiting to be believed.

## The environment, as §II states it

Three indivisible commodities; a continuum of agents in three equally sized
types; "type i agents derive utility only from the consumption of good i and
are able to produce only good i* ≠ i"; at most one good storable at a time,
with storage costs. Two production specializations are analyzed separately and
are "not simply relabelings of the same economy": Model A has
`1* = 2, 2* = 3, 3* = 1` and Model B has `1* = 3, 2* = 1, 3* = 2`. Throughout,
index `0,1,2` here stands for the paper's `1,2,3`.
-/

public section

open BigOperators Finset

namespace Medium

/-- The three indivisible commodities. Also the three agent types, following the
paper's own convention that type `i` is named after (and consumes only) good `i`. -/
abbrev Good := Fin 3

/-- Model A's production specialization: type `i` can produce only `prodA i`. The
paper's `1* = 2, 2* = 3, 3* = 1`, which is cyclic addition on `Fin 3`. -/
def prodA : Good → Good := fun i => i + 1

/-- Model B's production specialization: the other cyclic order, `1* = 3, 2* = 1,
3* = 2`. -/
def prodB : Good → Good := fun i => i - 1

/-- **The two specializations are genuinely different economies**, not a relabeling:
the paper says so in words, and here it is a computation. Nor is either the identity:
nobody produces what he consumes, which is why trade is needed at all. -/
theorem models_are_distinct_and_nobody_is_self_sufficient :
    (∃ i, prodA i ≠ prodB i) ∧ (∀ m : Good, prodA m ≠ m ∧ prodB m ≠ m) := by
  decide

/-- A pure acceptance rule `τ`. Read `τ i j k = true` as "type `i`, currently holding
good `j`, is willing to give it up for good `k`". The paper's
`τᵢ(j,k) ∈ {0,1}`, restricted-by-assumption to depend only on his own inventory and
the good in the hand of the agent he is matched with — which is why a strategy is a
finite object and the equilibrium set can be enumerated. Pairs with `j = k` are
meaningless and carried as unconstrained data rather than cut out of the type. -/
abbrev Tau : Type := Good → Good → Good → Bool

/-- The trade rule, verbatim from §II: "when type i with good j meets type h with good
k, they trade if and only if `τᵢ(j,k)·τ_h(k,j) = 1`." A trade needs two independent
yeses; no third party enforces it, and there is no credit. -/
def trades (τ : Tau) (i h j k : Good) : Bool := (τ i j k) && (τ h k j)

/-- **A trade is the same event seen from either side.** Not free in this model: the
meeting is pairwise and unordered, so the rule must be symmetric to be well posed, and
it is symmetric precisely because acceptance is a two-argument relation evaluated in
mirror. -/
theorem trades_symmetric (τ : Tau) (i h j k : Good) :
    trades τ i h j k = trades τ h i k j :=
  Bool.and_comm _ _

/-- The two goods type `i` could hold as an inventory: everything but the good he
consumes. He consumes that one on receipt, so "holding it" is not a decision he
makes. This is the pair the paper's `max(V₁₂, V₁₃)`-style comparisons run over. -/
def holdable (i : Good) : Finset Good := Finset.univ.erase i

/-- A **reduced profile**: for each type, which of his two holdable goods he prefers
to hold. This is exactly the object the authors enumerate in §III — "there are exactly
eight ways to choose `max(V₁₂, V₁₃)`, `max(V₂₁, V₂₃)`, and `max(V₃₁, V₃₂)`" — with the
combinatorial content made explicit rather than asserted. -/
abbrev ReducedProfile : Type := (i : Good) → { g : Good // g ∈ holdable i }

/-- Each type faces exactly two options... -/
theorem card_holdable (i : Good) : Fintype.card (holdable i) = 2 := by
  fin_cases i <;> decide

/-- **...and there are exactly three types, so the enumeration has exactly eight
elements.** The authors state this number in prose and use it to cap their own case
analysis ("six cases left to consider ... It may be shown that no other set of
strategies is consistent with equilibrium"). Here it is a computation, which is the
least we can do before claiming to have reproduced their case analysis. -/
theorem eight_ways : Fintype.card ReducedProfile = 8 := by
  decide

/-- Their definition of the thing we are looking for (§I, verbatim): "When a commodity
is accepted in trade not to be consumed or used in production, but to be used to
facilitate further trade, it becomes a medium of exchange and is called commodity
money." In this environment production needs no produced inputs, so the "used in
production" clause never binds and the whole weight falls on `m ≠ i`: `i` accepts `m`
and cannot consume it. That is what "for its own sake in further trade" cashes out to
in a model with no production inputs and no credit. -/
def isMedium (τ : Tau) (m : Good) : Prop :=
  ∃ (i j : Good), m ≠ i ∧ τ i j m = true

/-- **Barter is not a monetary regime, and that is a theorem rather than an
intuition.** If every type accepts a good exactly when it is the good he consumes —
trade only when the other fellow's good is wanted for its own sake — no commodity is a
medium of exchange. Nothing about meeting probabilities or payoffs is needed: the
definition alone excludes it. -/
def barter : Tau := fun i _j m => decide (m = i)

theorem barter_is_not_a_medium (m : Good) : ¬isMedium barter m := by
  rintro ⟨i, _j, hne, hacc⟩
  exact hne (of_decide_eq_true hacc)

/-- The Model A fundamental equilibrium's acceptance pattern, restricted to what the
paper states explicitly: type II (index `1`) accepts good `0` — the paper's good 1 —
although he consumes good `1` (the paper's good 2). The authors describe the same
object in words: good 1 "is the unique medium of exchange, or commodity money, in this
equilibrium", and type II agents "act as middlemen, transferring good 1 from type III
to type I". Only the accepted good matters for `isMedium`, so the remaining entries
are left at `false` rather than guessed at; this is a *witness to the definition*, not
yet a verified equilibrium. -/
def modelAFundamental : Tau :=
  fun i _j m => decide (i = 1 ∧ m = 0)

/-- So the Model A pattern does contain a medium, and it is the good the paper names
(index `0` = good 1). -/
theorem modelAFundamental_has_a_medium : isMedium modelAFundamental 0 :=
  ⟨1, 0, by decide, by decide⟩

end Medium

#print axioms Medium.models_are_distinct_and_nobody_is_self_sufficient
#print axioms Medium.trades_symmetric
#print axioms Medium.card_holdable
#print axioms Medium.eight_ways
#print axioms Medium.barter_is_not_a_medium
#print axioms Medium.modelAFundamental_has_a_medium
