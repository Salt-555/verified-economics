/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

public section

namespace Econ.MarginalValue

/-!
# The least important satisfaction: Menger's law, and what his numbers are

Source (Carl Menger, *Principles of Economics*, 1871, tr. Dingwall & Hoselitz, Mises Institute 2007
reprint; opened by me in `~/.hermes/cache/scratch/roth/menger.txt`, acquisition and the "cite by
chapter and section, not by this reprint's pages" rule recorded in `docs/citations.md` §4c). Chapter
II, the section that ends by stating the law, printed pp. 130–133; the free-good case is a few pages
later, printed pp. 139–140.

The law, as Menger states it (lines 4330–4335):

> Accordingly, in every concrete case, of all the satisfactions secured by means of the whole quantity
> of a good at the disposal of an economizing individual, only those that have the least importance to
> him are dependent on the availability of a given portion of the whole quantity. **Hence the value to
> this person of any portion of the whole available quantity of the good is equal to the importance to
> him of the satisfactions of least importance among those assured by the whole quantity and achieved
> with an equal portion.**

and the question it answers (lines 4317–4319):

> which satisfaction would not be attained if the economizing individual did not have the given unit at
> his disposal—that is, if he were to have command of a total amount smaller by that one unit?

His example, in his numbers (lines 4336–4370):

> Suppose that an individual needs 10 discrete units ... for the full satisfaction of all his needs for
> that good, that these needs vary in importance from 10 to 1, but that he has only 7 units ... what is
> the importance of the satisfactions that would be unattained if the individual concerned were to have
> only 6 instead of 7 units ...? ... only the least of all the satisfactions assured by the whole
> available quantity of seven units (i.e., the satisfaction whose importance was designated as **4**)
> would be lost ... Other things being equal, if only **5** units ... each discrete unit ... would have
> an importance ... expressed numerically by the figure **6**. If he had **3** units, each one would have
> an importance ... expressed numerically by the figure **8**. Finally, if he had but a **single** good,
> its importance would be equal to **10**.

and the free-good case (lines 4606–4621): drinking water "has no value whatsoever to us under ordinary
circumstances" because "no human need would have to remain unsatisfied if men were unable to command
some particular quantity of drinking water."

## What is proved

* `menger_value_table` — his four data points (7 units → 4, 5 → 6, 3 → 8, 1 → 10) come out of one
  construction, not four stipulations.
* `unit_value_positive_iff` — the scarcity threshold, as an if and only if: a unit has positive value
  **exactly between one unit held and the whole set of needs provided for**. `unit_value_of_surplus`
  is the water case: one unit more than there are needs has value zero.
* `unit_value_strictly_decreasing` — scarcer is dearer, on his own numbers, over the whole range where
  his rule speaks.
* `greedySet_invariant_under_strictMono` — **what "these are rank labels, not utilities" means
  formally.** Greedy selection is unchanged by any strictly increasing re-labelling of importance, so
  the choice the rule makes carries no cardinal information. This is the reason Menger must not be
  encoded with a differentiable utility function: such an encoding adds exactly the structure his own
  rule ignores.

## Faithfulness: where this is not Menger

* The ten needs with importances 10, 9, ..., 1 are **his** stipulation for this example; the
  strictly-decreasing-by-one shape is his, and nothing here claims ten needs is general.
* Menger's operational question is "what would be unattained with one unit fewer," and `unitValue` is
  built as exactly that, so the numerals are computed from the construction. His own hedge that free
  goods "usually" have no value (line 4620, "All this holds only for the ordinary circumstances of
  life", 4622) is **not** in our theorem: `unit_value_of_surplus` is exact, and the desert counterexample
  he gives two sentences later (a traveller's pound of water worth more than a pound of gold) is a
  change of needs, which our model would represent by changing the need set, not by softening the rule.
* `menger_total_value_rises_as_supply_falls` is **ours**, not his. He nowhere compares the total value
  of two stocks; it is a consequence of the rule as he gives it, and it is labelled in the ledger as a
  consequence rather than a quotation.
* No price, no exchange, no money, no other agent appears here. This is one economizing individual and
  one good. Menger's price theory comes later in the same chapter and is a separate map row.
* `Q = 0` is a degenerate input to a question that presupposes holding the good; the file states what
  the construction returns there rather than pretending Menger addressed it.
-/

/-! ## The ordinal part: why the labels carry no more information than the order -/

/-- **Greedy allocation from an ordinal ranking.** The `Q` most important satisfactions: those having
strictly fewer than `Q` satisfactions ranked above them. Nothing but comparisons is used. -/
def greedySet {α : Type} [Fintype α] [LinearOrder α]
    (importance : α → ℕ) (Q : ℕ) : Finset α :=
  Finset.filter (fun a => (Finset.univ.filter (fun b => importance b > importance a)).card < Q)
    Finset.univ

/-- **Menger's numbers are rank labels, and this is the theorem that says so.** Re-labelling importance
by any strictly increasing map leaves the greedy allocation exactly where it was. So whatever the rule
*chooses* is determined by the order alone; the figures 10, 9, ..., 1 are notation, and a model that
gave them cardinal weight — a differentiable utility, say — would be adding a structure this rule is
provably blind to. -/
theorem greedySet_invariant_under_strictMono {α : Type} [Fintype α] [LinearOrder α]
    (importance : α → ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : ℕ) :
    greedySet (fun a => φ (importance a)) Q = greedySet importance Q := by
  have hset : ∀ a : α, Finset.filter (fun b : α => φ (importance b) > φ (importance a)) Finset.univ
      = Finset.filter (fun b : α => importance b > importance a) Finset.univ := by
    intro a
    apply Finset.ext
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact StrictMono.lt_iff_lt hφ
  refine Finset.filter_congr (fun a _ => ?_)
  rw [hset a]

/-! ## Menger's example: ten needs ranked 10 down to 1 -/

/-- Menger's need set: ten needs, the first ranked 10, the last ranked 1. His stipulation, in his
figures, for the example at printed p. 132. -/
def needRank : Fin 10 → ℕ := fun k => 10 - k.val

/-- The satisfactions secured by holding `Q` units: the `Q` most important needs. -/
def secured (Q : ℕ) : Finset (Fin 10) :=
  Finset.filter (fun k : Fin 10 => k.val < Q) Finset.univ

/-- **Menger's operational question.** The satisfaction that would go unachieved if the holder had one
unit fewer. Empty when there was no satisfaction depending on the last unit — the free-good case. -/
def forgoneWithOneFewer (Q : ℕ) : Finset (Fin 10) :=
  secured Q \ secured (Q - 1)

/-- **The value of one unit of the stock**, defined as what Menger says it is: the importance of the
satisfaction that would not be attained with one unit fewer. -/
def unitValue (Q : ℕ) : ℕ := (forgoneWithOneFewer Q).sum needRank

/-- **His example, non-degenerate:** with 7 units, seven satisfactions are secured and the whole
construction is doing something. -/
theorem seven_units_secures_seven : (secured 7).card = 7 := by decide

/-- **Menger's four data points, computed rather than asserted:** with 7 units a unit is worth 4, with
5 it is worth 6, with 3 it is worth 8, with 1 it is worth 10. -/
theorem menger_value_table :
    unitValue 7 = 4 ∧ unitValue 5 = 6 ∧ unitValue 3 = 8 ∧ unitValue 1 = 10 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

/-- Holding at least ten units means holding every satisfaction the good can serve. -/
theorem secured_eq_univ_of_ge (Q : ℕ) (h : 10 ≤ Q) : secured Q = Finset.univ := by
  apply Finset.ext
  intro k
  simp only [secured, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun _ => trivial, fun _ => Nat.lt_of_lt_of_le k.isLt h⟩

/-- With between one and ten units, the unit that would be given up is the `Q`-th most important
need — the one ranked `11 - Q`. -/
theorem forgone_eq_singleton (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 10) :
    forgoneWithOneFewer Q = {⟨Q - 1, by omega⟩} := by
  apply Finset.ext
  intro k
  simp only [forgoneWithOneFewer, secured, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [Finset.mem_singleton]
  constructor
  · rintro ⟨ha, hb⟩
    apply Fin.ext
    show (k : ℕ) = Q - 1
    omega
  · intro h
    subst h
    show (Q - 1 : ℕ) < Q ∧ ¬(Q - 1 : ℕ) < Q - 1
    omega

/-- **The value of a unit on his numbers, in the range where his rule speaks.** -/
theorem unit_value_eq (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 10) : unitValue Q = 11 - Q := by
  rw [unitValue, forgone_eq_singleton Q h1 h2, Finset.sum_singleton]
  simp only [needRank]
  omega

/-- **The scarcity threshold, as an if and only if** (map row 69): a unit has positive value exactly
when the holder has at least one unit and no more than there are needs. -/
theorem unit_value_positive_iff (Q : ℕ) : 0 < unitValue Q ↔ 1 ≤ Q ∧ Q ≤ 10 := by
  constructor
  · intro h
    by_cases hq : Q ≤ 10
    · have hpos : 1 ≤ Q := by
        by_contra hz
        rw [not_le] at hz
        have hzero : unitValue 0 = 0 := by decide
        rw [show Q = 0 from Nat.eq_zero_of_le_zero (by omega)] at h
        rw [hzero] at h
        exact lt_irrefl 0 h
      exact ⟨hpos, hq⟩
    · have hge : 11 ≤ Q := by omega
      have hA : secured Q = Finset.univ := secured_eq_univ_of_ge Q (by omega)
      have hB : secured (Q - 1) = Finset.univ := secured_eq_univ_of_ge (Q - 1) (by omega)
      rw [unitValue, forgoneWithOneFewer, hA, hB, Finset.sdiff_self, Finset.sum_empty] at h
      exact (lt_irrefl 0 h).elim
  · rintro ⟨h1, h2⟩
    rw [unit_value_eq Q h1 h2]
    omega

/-- **The free good** (Menger's water, map row 69): one unit more than there are needs has value zero,
because no satisfaction depends on it. -/
theorem unit_value_of_surplus : unitValue 11 = 0 := by
  have hA : secured 11 = Finset.univ := secured_eq_univ_of_ge 11 (by omega)
  have hB : secured (11 - 1) = Finset.univ := secured_eq_univ_of_ge 10 (by omega)
  rw [unitValue, forgoneWithOneFewer, hA, hB, Finset.sdiff_self, Finset.sum_empty]

/-- **Scarcer is dearer**, over the whole range where his rule has something to say. -/
theorem unit_value_strictly_decreasing {Q₁ Q₂ : ℕ} (h1 : 1 ≤ Q₁) (hQ : Q₁ < Q₂) (h2 : Q₂ ≤ 10) :
    unitValue Q₂ < unitValue Q₁ := by
  rw [unit_value_eq Q₂ (by omega) h2, unit_value_eq Q₁ h1 (by omega)]
  omega

/-- **Ours, not his.** He nowhere totals two stocks. Adding up his own rule gives the consequence that
a smaller stock can be worth more in total than a larger one — 5 units at 6 each beat 7 units at 4
each — which is the downward-sloping valuation of a good in his own ordinal terms. -/
theorem menger_total_value_rises_as_supply_falls :
    5 * unitValue 5 > 7 * unitValue 7 := by
  rw [menger_value_table.1, menger_value_table.2.1]
  norm_num

/-! ## Audit -/

#print axioms greedySet_invariant_under_strictMono
#print axioms secured_eq_univ_of_ge
#print axioms forgone_eq_singleton
#print axioms unit_value_eq
#print axioms seven_units_secures_seven
#print axioms menger_value_table
#print axioms unit_value_positive_iff
#print axioms unit_value_of_surplus
#print axioms unit_value_strictly_decreasing
#print axioms menger_total_value_rises_as_supply_falls

end Econ.MarginalValue
