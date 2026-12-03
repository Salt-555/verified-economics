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

**Two units: the law fails without his premise.** `Pg` is a genuine agent of this file's model —
a `Pref`, strictly monotone in money left over on every row, `two_unit_law_is_false` — whose
chosen quantity is 1 at price 2 and 2 at price 3. The step from one unit to several is exactly
where the downward slope stops being a theorem of choice alone.

**With his premise it does not fail, and the proof needs nothing marginal.** Rothbard's many-unit
case is not monotonicity plus optimality. It is a buyer whose purchase is "determined by the
position of the sale good and the purchase good on his value scale" (printed p. 131), which gives
"lower maximum buying prices for each successive horse bought" (p. 124). Stated as `bestBuy`
against a ladder `V` of maximum buying prices, such a buyer's demand cannot rise with price — and
no monotonicity of `V` is assumed or used (`ladder_never_rises`). A *descending* ladder would be
an unnecessary extra: willingness to pay, by itself, already does the work.

**And our counterexample is not one of his buyers.** No ladder represents `Pg`
(`this_buyer_has_no_ladder`). At price 2 the chosen bundle `(1,4)` beats the affordable `(2,2)`,
forcing the second unit's maximum buying price below 2; at price 3 the chosen bundle `(2,0)`
beats the affordable `(1,3)`, forcing the same quantity above 3. The agent contradicts itself on
the exact object his argument is built from. So this file establishes that Rothbard's value-scale
premise is **load-bearing**, which is a different finding from the one this header used to
announce: not that it fails.

**Three sentences an adversarial reading removed** (`deleg_804034e6`), deleted rather than
softened because each was false as written: that the premise Rothbard named "does not close the
gap" (it closes it — `ladder_never_rises` is the proof); that "nothing ordinal closes it" (a
reservation ladder *is* an ordinal condition, and it closes it immediately); and that the
one-unit restriction was a "hidden premise" (he announces it at printed p. 122: "Up to this point
we have assumed, for the sake of simplicity and clarity, that each demander, as well as each
supplier, was limited to one unit of the good"). What he leaves unstated is only how much weight
he is placing on it, and his word for that weight is "reinforce".

**One attribution correction from the same reading.** The p. 120 sentence is about the **market**
demand curve — demanders with low maximum buying prices "will begin to drop out" — asserted under
the one-unit restriction. `one_unit_law_of_demand` is a per-buyer statement and is therefore
stronger: his market claim follows from ours by summing individual schedules, the operation he
himself prescribes at p. 124 ("they can be added to form a resultant demand curve"). At this
stage we prove more than he did, from less than he assumed.

The counterexample exhibits a quantity that rises with price. Calling it "Giffen" in the full
textbook sense would need an income-effect claim — inferiority in the numeraire — and no
declaration here examines behaviour across incomes, so the word is used in this file only in the
weak sense of an upward-sloping quantity-price pair. Nothing here claims Giffen goods are common,
or that demand usually slopes up.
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

/-! ### The counterexample inside the file's own framework

An adversarial reading (`deleg_804034e6`, task-1 leaf) found that the section above does not
touch `optimum` at all: `giffenRank` lives on `Fin 3 × Fin 7`, while `Pref.rank` lives on
`ℕ → ℕ → ℕ` and `optimum` quantifies over all of `ℕ × ℕ`. So no `Pref` instance and no
optimality fact appears in the refutation, and `Fin 3` silently deletes the bundle `q = 3`,
which is affordable at price 2 and income 6 in this file's own model. The definitions below
extend the table to all of `ℕ × ℕ` **without altering a single value on the original grid**,
and then prove the two optima over the full budget sets. This is the repair, not a new
example. -/

/-- Row functions of the original table, continued strictly increasingly past `m = 6`, which
the `Fin 7` type never exposes. -/
def r0 : ℕ → ℕ := fun m => if m = 6 then 30 else if m < 6 then m else m + 24

/-- Row 1 of the table, continued. -/
def r1 : ℕ → ℕ :=
  fun m => if m ≤ 2 then m else if m = 3 then 10 else if m = 4 then 50 else 51 + (m - 4)

/-- Row 2 of the table, continued. -/
def r2 : ℕ → ℕ := fun m => if m ≤ 1 then 40 + m else 45 + (m - 2)

/-- The original table extended to all of `ℕ × ℕ`: the file's rows for `q ≤ 2`, and the
identity for `q ≥ 3`, which is the lowest monotone choice available. -/
def grank (q m : ℕ) : ℕ :=
  if q = 0 then r0 m else if q = 1 then r1 m else if q = 2 then r2 m else m

theorem r0_lt (m) (h : m < 6) : r0 m = m := by
  unfold r0; rw [if_neg (show ¬ (m = 6) by omega), if_pos h]

theorem r0_6 : r0 6 = 30 := rfl

theorem r0_gt (m) (h : 6 < m) : r0 m = m + 24 := by
  unfold r0
  rw [if_neg (show ¬ (m = 6) by omega), if_neg (show ¬ (m < 6) by omega)]

theorem r1_le (m) (h : m ≤ 2) : r1 m = m := by unfold r1; rw [if_pos h]

theorem r1_3 : r1 3 = 10 := rfl

theorem r1_4 : r1 4 = 50 := rfl

theorem r1_gt (m) (h : 4 < m) : r1 m = 51 + (m - 4) := by
  unfold r1
  rw [if_neg (show ¬ (m ≤ 2) by omega), if_neg (show ¬ (m = 3) by omega),
      if_neg (show ¬ (m = 4) by omega)]

theorem r2_le (m) (h : m ≤ 1) : r2 m = 40 + m := by unfold r2; rw [if_pos h]

theorem r2_gt (m) (h : 1 < m) : r2 m = 45 + (m - 2) := by
  unfold r2; rw [if_neg (show ¬ (m ≤ 1) by omega)]

/-- The extension agrees with the original table at every one of its 21 points. Nothing in
the repair changes a committed value. -/
theorem extends_giffenRank :
    ∀ q : Fin 3, ∀ m : Fin 7, grank q.val m.val = giffenRank q m := by decide

/-- Behavioural axiom on every row, for all of `ℕ` and not just the seven columns the
original table could see. -/
theorem grank_mono : ∀ q m m', m < m' → grank q m < grank q m' := by
  intro q m m' h
  rcases q with _|_|_|q
  · show r0 m < r0 m'
    rcases (by omega : m < 6 ∨ m = 6 ∨ 6 < m) with h1|h1|h1
    · rw [r0_lt m h1]
      rcases (by omega : m' < 6 ∨ m' = 6 ∨ 6 < m') with h2|h2|h2
      · rw [r0_lt m' h2]; omega
      · rw [h2, r0_6]; omega
      · rw [r0_gt m' h2]; omega
    · rw [h1, r0_6]
      rcases (by omega : m' = 6 ∨ 6 < m') with h2|h2
      · rw [h2, r0_6]; omega
      · rw [r0_gt m' h2]; omega
    · rw [r0_gt m h1]
      have h2 : 6 < m' := by omega
      rw [r0_gt m' h2]; omega
  · show r1 m < r1 m'
    rcases (by omega : m ≤ 2 ∨ m = 3 ∨ m = 4 ∨ 4 < m) with h1|h1|h1|h1
    · rw [r1_le m h1]
      rcases (by omega : m' ≤ 2 ∨ m' = 3 ∨ m' = 4 ∨ 4 < m') with h2|h2|h2|h2
      · rw [r1_le m' h2]; omega
      · rw [h2, r1_3]; omega
      · rw [h2, r1_4]; omega
      · rw [r1_gt m' h2]; omega
    · rw [h1, r1_3]
      rcases (by omega : m' = 3 ∨ m' = 4 ∨ 4 < m') with h2|h2|h2
      · rw [h2, r1_3]; omega
      · rw [h2, r1_4]; omega
      · rw [r1_gt m' h2]; omega
    · rw [h1, r1_4]
      rcases (by omega : m' = 4 ∨ 4 < m') with h2|h2
      · rw [h2, r1_4]; omega
      · rw [r1_gt m' h2]; omega
    · rw [r1_gt m h1]
      have h2 : 4 < m' := by omega
      rw [r1_gt m' h2]; omega
  · show r2 m < r2 m'
    rcases (by omega : m ≤ 1 ∨ 1 < m) with h1|h1
    · rw [r2_le m h1]
      rcases (by omega : m' ≤ 1 ∨ 1 < m') with h2|h2
      · rw [r2_le m' h2]; omega
      · rw [r2_gt m' h2]; omega
    · rw [r2_gt m h1]
      have h2 : 1 < m' := by omega
      rw [r2_gt m' h2]; omega
  · exact h

/-- The counterexample as a genuine agent of this file's model. -/
def Pg : Pref := ⟨grank, grank_mono⟩

/-- At price 2 and income 6, `(1, 4)` is optimal over the **whole** budget set, including
the three-unit bundle the earlier `Fin 3` presentation deleted. -/
theorem giffen_optimum_price2 : optimum Pg 2 6 1 4 := by
  refine ⟨?_, ?_⟩
  · unfold affordable; omega
  · intro q m h
    unfold affordable at h
    have hq : q ≤ 3 := by omega
    have hm : m ≤ 6 := by omega
    interval_cases q <;> interval_cases m <;>
      first | decide | (exfalso; omega)

/-- At price 3 and income 6, `(2, 0)` is optimal over the whole budget set. -/
theorem giffen_optimum_price3 : optimum Pg 3 6 2 0 := by
  refine ⟨?_, ?_⟩
  · unfold affordable; omega
  · intro q m h
    unfold affordable at h
    have hq : q ≤ 2 := by omega
    have hm : m ≤ 6 := by omega
    interval_cases q <;> interval_cases m <;>
      first | decide | (exfalso; omega)

/-- **The two-unit analogue of the law of demand is false inside this file's own framework.**
A `Pref` whose chosen quantity is 1 at price 2 and 2 at price 3, with the behavioural axiom
holding on every row. This is the statement the earlier table-only declarations were standing
in for. -/
theorem two_unit_law_is_false :
    optimum Pg 2 6 1 4 ∧ optimum Pg 3 6 2 0 ∧ 2 < 3 ∧ 1 < 2 :=
  ⟨giffen_optimum_price2, giffen_optimum_price3, by decide, by decide⟩

/-! ### Rothbard's premise, stated properly, and what it buys him

An adversarial source reading (`deleg_804034e6`, task-2 leaf, quoting `mes_ch2.txt` at printed
pp. 124 and 131) established that the counterexample above is **not** an instance of what
Rothbard assumed. His many-unit case is not "monotonicity plus optimality"; it is a buyer whose
purchase is "determined by the position of the sale good and the purchase good on his value
scale", which yields "lower maximum buying prices for each successive horse bought". This
section states that premise and proves that it closes the gap — which means our counterexample
refutes a weakened reconstruction, not him. -/

/-- A value-scale buyer's objective: the value of the units bought minus their cost. No
monotonicity of `V` is required, and none is used below. -/
def surplus (V : ℕ → ℤ) (p : ℤ) (q : ℕ) : ℤ := (Finset.range q).sum V - (q : ℤ) * p

/-- What such a buyer buys at price `p`: a quantity maximizing `surplus`. Income is
deliberately absent, and the omission is stated rather than hidden: this is the
willingness-to-pay reading that matches "maximum buying price", and it is weaker than a
budget-constrained demand claim. -/
def bestBuy (V : ℕ → ℤ) (p : ℤ) (q : ℕ) : Prop :=
  ∀ q' : ℕ, surplus V p q' ≤ surplus V p q

/-- **A value-scale buyer's demand cannot rise with price, and no diminishing marginal
utility is needed to see it.** Any ladder `V` will do. The proof is the two revealed
preferences: buying `q` when cheap says the extra units are not worth their low cost, and
buying more when dear says they are worth their high cost. -/
theorem ladder_never_rises (V : ℕ → ℤ) {p p' : ℤ} (hpp : p < p') {q q' : ℕ}
    (hq : bestBuy V p q) (hq' : bestBuy V p' q') : q' ≤ q := by
  by_contra hnot
  have hlt : q < q' := Nat.lt_of_not_ge hnot
  have hle : q ≤ q' := Nat.le_of_lt hlt
  have hn : (0 : ℤ) < ((q' - q : ℕ) : ℤ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have key (x y : ℕ) (hxy : x ≤ y) (c : ℤ) :
      surplus V c y - surplus V c x = (Finset.Ico x y).sum V - ((y - x : ℕ) : ℤ) * c := by
    unfold surplus
    rw [← Finset.sum_range_add_sum_Ico _ hxy, Nat.cast_sub hxy]
    ring
  have hED : (surplus V p' q' - surplus V p' q) - (surplus V p q' - surplus V p q)
      = ((q' - q : ℕ) : ℤ) * p - ((q' - q : ℕ) : ℤ) * p' := by
    rw [key q q' hle p', key q q' hle p]
    ring
  have hneg : ((q' - q : ℕ) : ℤ) * p - ((q' - q : ℕ) : ℤ) * p' < 0 := by
    have hmul := mul_lt_mul_of_pos_left hpp hn
    linarith
  have hA : surplus V p q' - surplus V p q ≤ 0 := sub_nonpos.mpr (hq q')
  have hB : 0 ≤ surplus V p' q' - surplus V p' q := sub_nonneg.mpr (hq' q)
  linarith

/-- A ladder **represents** a preference when one bundle is ranked below another exactly when
its units-value plus money left over is smaller. This is "determined by the position of the
sale good and the purchase good on his value scale" made explicit. -/
def RepresentedBy (P : Pref) (V : ℕ → ℤ) : Prop :=
  ∀ q m q' m', P.rank q m < P.rank q' m' ↔
    (Finset.range q).sum V + (m : ℤ) < (Finset.range q').sum V + (m' : ℤ)

/-- **Our counterexample is not a value-scale buyer, for any ladder.** At price 2 the chosen
bundle beats `(2,2)`, which forces the second unit's maximum buying price below 2; at price 3
the chosen bundle beats `(1,3)`, which forces it above 3. So Rothbard's premise excludes this
agent outright. What the file establishes is that his premise is **load-bearing** — drop it
and the reversal is realizable — not that it fails. -/
theorem this_buyer_has_no_ladder (V : ℕ → ℤ) (hV : RepresentedBy Pg V) : False := by
  have hA : Pg.rank 2 2 < Pg.rank 1 4 := by decide
  have hB : Pg.rank 1 3 < Pg.rank 2 0 := by decide
  rw [RepresentedBy] at hV
  have h1 := (hV 2 2 1 4).mp hA
  have h2 := (hV 1 3 2 0).mp hB
  -- (range 2).sum V and (range 1).sum V are shared atoms A, B: h1 forces A - B < 2, h2
  -- forces A - B > 3.
  omega

end Demand

#print axioms Demand.one_unit_law_of_demand
#print axioms Demand.one_unit_law_of_demand'_exists
#print axioms Demand.giffen_monotone
#print axioms Demand.giffen_demand_rises
#print axioms Demand.giffen_reversal_is_strict
#print axioms Demand.giffen_feasible
#print axioms Demand.giffen_cycle_leg_missing
#print axioms Demand.two_unit_law_is_false
#print axioms Demand.giffen_optimum_price2
#print axioms Demand.giffen_optimum_price3
#print axioms Demand.grank_mono
#print axioms Demand.extends_giffenRank
#print axioms Demand.ladder_never_rises
#print axioms Demand.this_buyer_has_no_ladder
#print axioms Demand.r0_lt
#print axioms Demand.r0_6
#print axioms Demand.r0_gt
#print axioms Demand.r1_le
#print axioms Demand.r1_3
#print axioms Demand.r1_4
#print axioms Demand.r1_gt
#print axioms Demand.r2_le
#print axioms Demand.r2_gt
