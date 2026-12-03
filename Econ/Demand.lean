/-
Copyright (c) 2026 Salt-555. All rights reserved.
Released under the Apache-2.0 license. See LICENSE.
-/
import Mathlib.Tactic

/-!
# The law of demand: exactly how much it costs, and where it breaks

Source (primary, opened and grep-verified on this machine; `docs/citations.md` §4c names
the reader and the cached file, and records that several sentences circulating in this
literature are phantoms — including "the demand curve can never run up and to the right",
which gets zero hits). Rothbard, *Man, Economy, and State*, ch. 2, printed p. 120:

> It is evident that, as the price increases, new suppliers with higher minimum selling
> prices are brought into the market, while demanders with low maximum buying prices will
> begin to drop out. Therefore, as the price decreases, the quantity demanded must always
> either remain the same or increase, never decrease.

and at printed pp. 124–125, where he is explicit that passing from one unit to several
needed help:

> The effect of allowing more than one unit to be demanded by each buyer brings in the law
> of marginal utility to reinforce the aforementioned rule that the demand curve is
> rightward-sloping as the price decreases

The claim is presented as apodictic — a theorem about action itself, with the value scale
doing the work. This file settles what the argument is actually worth, in two pieces that
point in opposite directions.

**One unit: the law is free, and the value scale is not what buys it.** `one_unit_law_of_demand`
holds from revealed preference plus one axiom — more money left over is strictly better —
with no cardinal utility, no diminishing marginal utility, no convexity, no continuity,
and no assumption at all about how the buyer ranks the good. The reason is purely
geometric: at the low price, "buy one and keep the change" is affordable, and at the high
price, "buy nothing and keep everything" is affordable. Both comparisons are available in
every case, so a reversal is a three-link cycle.

**Two units: the law fails, and the premise he called on does not prevent it.**
`giffenRank` is a fully specified preference over a finite budget set that is *strictly
monotone in money left over* — the one behavioural axiom the file assumes — and whose
demand is one unit at price 2 and two units at price 3. So the step from one unit to
several is not a technicality; it is exactly where the downward slope stops being a
theorem of choice. Note what this says about the p. 124–125 passage: Rothbard recruited
the *law of marginal utility* to plug that gap. The gap is real, and that is not the
premise which closes it. Nothing ordinal closes it, because the counterexample is ordinal
by construction — its ranking is complete and transitive because it is a ranking.

Both halves matter for the praxeological programme. The one-unit result is the good news:
a genuine theorem that needs far less than the school claims. The two-unit result is the
bad news, and it is not a refutation of Rothbard's economics but of his method claim: a
proposition he derived from the action axiom alone carries a hidden premise about how many
units a buyer may purchase, which is a modelling choice, not a truth about purposeful
behavior.

The counterexample is a Giffen case in the standard sense — strongly inferior in the
numeraire. Nothing here claims Giffen goods are common, or that demand usually slopes up.
The claim is narrower and is the one that matters for a proof assistant: it identifies
which premise is load-bearing, and it shows the premise Rothbard named is not it.
-/

namespace Demand

/-- A purchase situation: `q` units at price `p`, income `M`, `m` units of the numeraire
left unspent. The numeraire is money-as-composite, the standard two-dimensional reduction. -/
def affordable (p M q m : ℕ) : Prop := q * p + m ≤ M

/-- A preference is a ranking into `ℕ`, so it is complete and transitive automatically:
this is the ordinal case, where only the order of the ranks carries meaning. The single
behavioural axiom is `money_mono` — holding units fixed, more money left over is strictly
better. -/
structure Pref where
  rank : ℕ → ℕ → ℕ
  money_mono : ∀ q m m', m < m' → rank q m < rank q m'

/-- `q` units with `m` left over is *an* optimum at price `p`: feasible, and ranked at
least as high as every feasible alternative. -/
def optimum (P : Pref) (p M q m : ℕ) : Prop :=
  affordable p M q m ∧
    ∀ q' m', affordable p M q' m' → P.rank q' m' ≤ P.rank q m

/-! ## One unit: the law of demand, with no value-scale hypothesis -/

/-- **One-unit law of demand.** Income buys at most one unit. A buyer who does NOT buy at
the low price `p` and DOES buy at the higher price `p'` is inconsistent, and the
inconsistency uses `money_mono` and nothing else.

No hypothesis whatsoever is used about how the buyer ranks the good itself: no diminishing
marginal utility, no value scale, no continuity, no convexity. The price hypothesis
`1 ≤ p` is named `_hp` because the proof never touches it — the argument also covers a
free good — but it is stated so the intended domain is on the record. -/
theorem one_unit_law_of_demand (P : Pref) (M p p' : ℕ) (_hp : 1 ≤ p) (hpp : p < p')
    (hbuy : p' ≤ M)
    (hlow : optimum P p M 0 M)
    (hhigh : optimum P p' M 1 (M - p')) : False := by
  -- At the low price, "buy one, keep the change" was affordable and rejected.
  have h₁ : P.rank 1 (M - p') ≤ P.rank 0 M :=
    hlow.2 1 (M - p') (by unfold affordable at *; omega)
  -- At the high price, "buy none, keep everything" was affordable and rejected.
  have h₂ : P.rank 0 M ≤ P.rank 1 (M - p') :=
    hhigh.2 0 M (by unfold affordable at *; omega)
  -- Buying one at the LOW price leaves strictly more money than buying one at the high.
  have h₃ : P.rank 1 (M - p') < P.rank 1 (M - p) :=
    P.money_mono 1 (M - p') (M - p) (by omega)
  -- And that bundle too was affordable, hence also rejected.
  have h₄ : P.rank 1 (M - p) ≤ P.rank 0 M :=
    hlow.2 1 (M - p) (by unfold affordable at *; omega)
  omega

/-- The same fact with the choice made explicit rather than assumed, which is how a
referee will want it: if some optimum at the low price buys nothing, no optimum at the
higher price can buy one. -/
theorem one_unit_law_of_demand'_exists (P : Pref) (M p p' : ℕ) (hp : 1 ≤ p) (hpp : p < p')
    (hbuy : p' ≤ M)
    (hlow : ∃ m, optimum P p M 0 m)
    (hhigh : ∃ m, optimum P p' M 1 m) : False := by
  obtain ⟨m₀, h₀⟩ := hlow
  obtain ⟨m₁, h₁⟩ := hhigh
  -- An optimum that buys nothing must leave all income unspent, or money-monotonicity
  -- would prefer the same `q = 0` with more left over.
  have hm₀ : m₀ = M := by
    have hle : m₀ ≤ M := by
      have h := h₀.1
      unfold affordable at h
      omega
    by_contra hne
    have hlt : m₀ < M := lt_of_le_of_ne hle hne
    have hmono := P.money_mono 0 m₀ M hlt
    have hdom := h₀.2 0 M (by unfold affordable; omega)
    omega
  have hm₁ : m₁ = M - p' := by
    have hle : m₁ ≤ M - p' := by
      have h := h₁.1
      unfold affordable at h
      omega
    by_contra hne
    have hlt : m₁ < M - p' := lt_of_le_of_ne hle hne
    have hmono := P.money_mono 1 m₁ (M - p') hlt
    have hdom := h₁.2 1 (M - p') (by unfold affordable; omega)
    omega
  rw [hm₀] at h₀
  rw [hm₁] at h₁
  exact one_unit_law_of_demand P M p p' hp hpp hbuy h₀ h₁

/-! ## Two units: the law fails, with monotonicity intact

A fully specified preference over the budget set with income 6 and prices 2 and 3.
Read the rows as units bought, the columns as money left over:

```text
          m =  0   1   2   3   4   5   6
    q=0:     0   1   2   3   4   5  30
    q=1:     0   1   2  10  50  52  53
    q=2:    40  41  45  46  47  48  49
```

Every row is strictly increasing left to right, which is `money_mono`, and that is checked
rather than assumed — a counterexample that broke the axiom would prove nothing. -/

def giffenRank (q : Fin 3) (m : Fin 7) : ℕ :=
  if q.val = 0 then
    if m.val = 6 then 30 else m.val
  else if q.val = 1 then
    if m.val ≤ 2 then m.val
    else if m.val = 3 then 10
    else if m.val = 4 then 50
    else 51 + (m.val - 4)
  else if m.val ≤ 1 then 40 + m.val else 45 + (m.val - 2)

/-- **The counterexample respects the behavioural axiom.** `giffenRank` is strictly
increasing in money left over, in every row. Exhaustive check, no axiom used. -/
theorem giffen_monotone : ∀ q : Fin 3, ∀ m₁ m₂ : Fin 7,
    m₁.val < m₂.val → giffenRank q m₁ < giffenRank q m₂ := by
  decide

/-- **Demand rises with price.** Income 6. At price 2, the bundle "one unit, 4 left" beats
every feasible bundle; at price 3, the bundle "two units, 0 left" beats every feasible
bundle. So the chosen quantity goes from 1 to 2 as the price goes from 2 to 3. Both
halves checked exhaustively over each budget set. -/
theorem giffen_demand_rises :
    (∀ q : Fin 3, ∀ m : Fin 7, q.val * 2 + m.val ≤ 6 → giffenRank q m ≤ giffenRank 1 4) ∧
    (∀ q : Fin 3, ∀ m : Fin 7, q.val * 3 + m.val ≤ 6 → giffenRank q m ≤ giffenRank 2 0) := by
  decide

/-- The inequalities are strict off the chosen bundle, so this is a reversal and not a tie:
at price 2, one unit beats the best two-unit and best zero-unit purchase, and at price 3,
two units beats the best one-unit and best zero-unit purchase. -/
theorem giffen_reversal_is_strict :
    giffenRank 1 4 > giffenRank 2 2 ∧ giffenRank 1 4 > giffenRank 0 6 ∧
    giffenRank 2 0 > giffenRank 1 3 ∧ giffenRank 2 0 > giffenRank 0 6 := by
  decide

/-- Bookkeeping for the display: the two chosen purchases really are feasible at the
stated prices and income. -/
theorem giffen_feasible : 1 * 2 + 4 ≤ 6 ∧ 2 * 3 + 0 ≤ 6 := by decide

/-- And the reason the one-unit theorem cannot be stretched to cover this case: at price 2
the bundle "buy two, keep the change" is affordable, so it constrains the price-2 choice,
while at price 3 the bundle "buy one, as chosen at price 2" is *not* affordable
(`1 * 3 + 4 = 7 > 6`), so the second leg of the cycle is simply unavailable. That, and not
anything about utility, is the difference between the two results in this file. -/
theorem giffen_cycle_leg_missing : 2 * 2 + 2 ≤ 6 ∧ ¬(1 * 3 + 4 ≤ 6) := by decide

end Demand

#print axioms Demand.one_unit_law_of_demand
#print axioms Demand.one_unit_law_of_demand'_exists
#print axioms Demand.giffen_monotone
#print axioms Demand.giffen_demand_rises
#print axioms Demand.giffen_reversal_is_strict
#print axioms Demand.giffen_feasible
#print axioms Demand.giffen_cycle_leg_missing
