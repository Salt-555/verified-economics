/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

public import Econ.Pipeline

open Econ.Pipeline

public section

namespace Econ.Processes

/-!
# Overlapping processes: what a "structure" is, and what the sum hides

Hayek's sentence (Prices and Production, "A Reply to a Criticism" §II, printed p. 139) speaks of a
**structure**: several processes running at once. The same page splits the investable fund three
ways — "part of the fund available will be used to start new processes, part to advance processes
which are already under way, and part to complete the most advanced processes"
(`~/.hermes/cache/scratch/hayek/pp.txt` lines 4776–4780; primary text opened, acquisition in
`docs/citations.md` §4d). `Econ/Pipeline.lean` runs its two counterexamples on a single need
schedule. The fair objection is that a lone schedule is not a structure at all.

This file answers the objection as a theorem, and finds a structural fact in the same place. A
process is a dated requirement schedule; an economy is a finite list of them; the economy's need at
a date is their sum. Then:

* the buffer schedule `(10, 6, 2)` and the missed-failure schedule `(10, 6, 3)` are each the sum of
  three ordinary winding-down processes (`needA_is_three_processes`, `needC_is_three_processes`),
  and both verdicts carry over unchanged (`three_process_buffer_covered`,
  `three_process_missed_failure_fails`); so neither counterexample required a single process
  calling for 10, then 6, then 2, which no real process does;
* the decomposition is **not** pinned down by the schedule (`decomposition_not_unique`): the fund
  pays sums, and the sum underdetermines what is running;
* the structural fact behind Hayek's own three-way split: a sum of schedules that each ask for no
  more at date 1 than at date 0 also asks for no more (`aggregate_noninc_of_processes_noninc`), so an aggregate need can
  **rise** only if some process is ramping up (`rising_aggregate_needs_a_ramping_process`). His
  statistic is "a maximum rate at which the rate of saving may fall off" (printed p. 139), which
  exists whatever the need does; what fails to denote when the need *rises* is his identification
  of that maximum with "this rate, at which the need ... decreases". **Reading, not text:** we take
  the signed reading, under which the quantity exists and goes negative, because that is the one
  `Econ/Pipeline.lean`'s `need_decay_can_be_negative` proves and the one its non-discrimination
  result needs -- a test nothing satisfies cannot be passed by every positive fall-off. The
  unsigned reading ("undefined rather than merely negative") is a different choice and carries a
  different argument; this file does not hold both.

**Faithfulness: where this is not Hayek's model.** No interest rate, no price, no monetary
disequilibrium and no entrepreneur appears here. Processes are *given* schedules, not chosen by
anyone; nothing in this file starts one, so the last theorem is a statement about sums and "has
started" is read as "the schedule is larger at date 1 than at date 0". Nothing here is a claim about
why structures look as they do. The numerals are ours, not Hayek's.

**Encoding note.** Each schedule below is written as an `if`-chain on the date rather than by
pattern matching, so its value at an arbitrary later date reduces. A presentation choice, with no
economic content.
-/

/-- A **process** is a dated requirement schedule: `p t` is the call on the fund falling due at
date `t`. -/
abbrev Process := ℕ → ℝ

/-- The economy's total requirement at date `t`: what its processes demand together. -/
@[expose] def aggregate (procs : List Process) (t : ℕ) : ℝ :=
  (procs.map (fun p => p t)).sum

/-- **Feasibility for a list of processes**, over the same three live dates `covers` uses, so the
Pipeline verdicts transfer without introducing a second modelling choice. It is a *projection*:
`feasibleEveryDate` is the every-date version, `feasible_of_feasibleEveryDate` the sound
direction, and `window_misses_a_late_bill` an economy that passes here and fails there. -/
@[expose] def feasible (procs : List Process) (S₀ d : ℝ) : Prop :=
  aggregate procs 0 ≤ S₀ ∧ aggregate procs 1 ≤ S₀ - d ∧ aggregate procs 2 ≤ S₀ - 2 * d

/-- **Every date, not just the three live ones.** `feasible` reads dates 0, 1 and 2 because
that is what `Econ/Pipeline.lean`'s `covers` reads; this predicate reads the whole schedule. -/
@[expose] def feasibleEveryDate (procs : List Process) (S₀ d : ℝ) : Prop :=
  ∀ t : ℕ, aggregate procs t ≤ S₀ - ↑t * d

/-- **The window is the sound half.** If every date's bill is covered then the three dates the
window reads are covered. The converse is false, and `window_misses_a_late_bill` below is the
economy that fails it, so no theorem in this file may be read as policing a whole schedule. -/
theorem feasible_of_feasibleEveryDate (procs : List Process) (S₀ d : ℝ)
    (h : feasibleEveryDate procs S₀ d) : feasible procs S₀ d := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h 0
  · simpa using h 1
  · simpa using h 2

/-- A schedule that asks for nothing on the three dates the window reads, and 100 at date 3. -/
@[expose] def procLate : Process := fun t => if t = 3 then 100 else 0

/-- **The window's blind spot.** This economy passes `feasible` against a fund of 10 releasing 1
per date, and it is not feasible on every date: 100 falls due at date 3 against a fund of 7.
Every feasibility verdict in this file is about a three-date projection, and this is the
witness that the projection is a real choice rather than a harmless simplification. -/
theorem window_misses_a_late_bill :
    feasible [procLate] 10 1 ∧ ¬ feasibleEveryDate [procLate] 10 1 ∧
      aggregate [procLate] 3 > 10 - 3 * (1 : ℝ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · norm_num [feasible, aggregate, procLate]
  · norm_num [feasible, aggregate, procLate]
  · norm_num [feasible, aggregate, procLate]
  · intro h
    have h3 := h 3
    norm_num [feasibleEveryDate, aggregate, procLate] at h3
  · norm_num [aggregate, procLate]

/-! ## Sums, and what they hide -/

/-- The date-by-date sum of a list is its first process plus the sum of the rest. -/
theorem aggregate_cons (p : Process) (ps : List Process) (t : ℕ) :
    aggregate (p :: ps) t = p t + aggregate ps t := by
  simp [aggregate, List.sum_cons]

/-- The sum of no processes is zero at every date. -/
theorem aggregate_nil (t : ℕ) : aggregate [] t = 0 := by simp [aggregate]

/-! ## The two Pipeline schedules, decomposed into processes -/

/-- Three winding-down processes whose needs sum to `(10, 6, 2)`. -/
@[expose] def procA : Process :=
  fun t => if t = 0 then 6 else if t = 1 then 4 else if t = 2 then 1 else 0

/-- The second process of the `(10, 6, 2)` decomposition: a shorter one, `(3, 1)`. -/
@[expose] def procB : Process :=
  fun t => if t = 0 then 3 else if t = 1 then 1 else 0

/-- The third process of the `(10, 6, 2)` decomposition: a level one, `(1, 1, 1)`. -/
@[expose] def procC : Process :=
  fun t => if t = 0 then 1 else if t = 1 then 1 else if t = 2 then 1 else 0

/-- The Pipeline buffer schedule `(10, 6, 2)` **is** the pointwise sum of three processes. Nothing
in the buffer counterexample needed a single process that consumes 10, then 6, then 2. -/
theorem needA_is_three_processes : ∀ t, aggregate [procA, procB, procC] t = needA t := by
  intro t
  match t with
  | 0 | 1 | 2 =>
      norm_num [aggregate, procA, procB, procC, needA]
  | k + 3 =>
      simp [aggregate, procA, procB, procC, needA]

/-- The first process of the second `(10, 6, 2)` decomposition: `(4, 4, 2)`. -/
@[expose] def procD : Process :=
  fun t => if t = 0 then 4 else if t = 1 then 4 else if t = 2 then 2 else 0

/-- The second process of the second `(10, 6, 2)` decomposition: `(4, 1)`. -/
@[expose] def procE : Process :=
  fun t => if t = 0 then 4 else if t = 1 then 1 else 0

/-- The third process of the second `(10, 6, 2)` decomposition: `(2, 1)`. -/
@[expose] def procF : Process :=
  fun t => if t = 0 then 2 else if t = 1 then 1 else 0

/-- A *different* three-process decomposition of the same schedule. The fund pays sums, so it
cannot tell these two economies apart. This statement only supplies the second decomposition;
that the two are genuinely different economies -- in no order, not a relabelling -- is
`decompositions_differ`, and the pair is what earns the name. -/
theorem decomposition_not_unique : ∀ t, aggregate [procD, procE, procF] t = needA t := by
  intro t
  match t with
  | 0 | 1 | 2 =>
      norm_num [aggregate, procD, procE, procF, needA]
  | k + 3 =>
      simp [aggregate, procD, procE, procF, needA]

/-- A statistic no reordering changes: the sum of the squares of the date-0 bills. Two trios
with different values of it cannot be the same trio in any order. -/
@[expose] def billSq0 (procs : List Process) : ℝ := (procs.map (fun p => (p 0) ^ 2)).sum

/-- **The two trios are different economies, in no order.** Their date-0 bills are `(6, 3, 1)`
and `(4, 4, 2)`; both sum to 10, which is why the fund cannot tell them apart, while the sum of
squares -- which no reordering of a trio changes -- is 46 against 36. -/
theorem decompositions_differ : [procA, procB, procC] ≠ [procD, procE, procF] := by
  intro h
  have vA : billSq0 [procA, procB, procC] = (46 : ℝ) := by
    simp only [billSq0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num [procA, procB, procC]
  have vD : billSq0 [procD, procE, procF] = (36 : ℝ) := by
    simp only [billSq0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    norm_num [procD, procE, procF]
  have same : billSq0 [procA, procB, procC] = billSq0 [procD, procE, procF] := by rw [h]
  rw [vA, vD] at same
  exact (by norm_num : (46 : ℝ) ≠ 36) same

/-- Three winding-down processes whose needs sum to the missed-failure schedule `(10, 6, 3)`. -/
@[expose] def procG : Process :=
  fun t => if t = 0 then 6 else if t = 1 then 4 else if t = 2 then 2 else 0

/-- The second process of the `(10, 6, 3)` decomposition: `(3, 1, 1)`. -/
@[expose] def procH : Process :=
  fun t => if t = 0 then 3 else if t = 1 then 1 else if t = 2 then 1 else 0

/-- The third process of the `(10, 6, 3)` decomposition: `(1, 1)`. -/
@[expose] def procI : Process :=
  fun t => if t = 0 then 1 else if t = 1 then 1 else 0

/-- The missed-failure schedule `(10, 6, 3)` is likewise a sum of three winding-down processes. **None of the three is ramping up** (you can read it off the definitions below; it is formalized nowhere in this file, and the sum identity above would not license it): the false negative below does not come from a process
starting, which is what makes it hard to dismiss. -/
theorem needC_is_three_processes : ∀ t, aggregate [procG, procH, procI] t = needC t := by
  intro t
  match t with
  | 0 | 1 | 2 =>
      norm_num [aggregate, procG, procH, procI, needC]
  | k + 3 =>
      simp [aggregate, procG, procH, procI, needC]

/-! ## Both Pipeline verdicts hold of the three-process economies -/

/-- **The buffer, as a structure.** Three overlapping processes, budget `12`, fall-off `5`: every
live date is covered, so the economy completes even though `5` outruns the instantaneous decay of
the need. This is the Pipeline buffer example with no single-process schedule in sight. -/
theorem three_process_buffer_covered : feasible [procA, procB, procC] 12 5 := by
  norm_num [feasible, aggregate, procA, procB, procC]

/-- **The missed failure, as a structure.** Three overlapping winding-down processes, budget `10`,
fall-off `3.9`: date 2 is uncovered (`3` is due, `2.2` is left). All three processes ask for no more at
date 1 than at date 0 (`procI` is flat, 1 then 1), so nothing here is a process starting — yet the fund runs out. -/
theorem three_process_missed_failure_fails : ¬ feasible [procG, procH, procI] 10 3.9 := by
  intro h
  obtain ⟨-, -, h2⟩ := h
  norm_num [aggregate, procG, procH, procI] at h2

/-! ## The structural fact: only a starting process can make the need rise -/

/-- A sum of schedules that each ask for no more at date 1 than at date 0 also asks for no
more. Weakly: `procC`, `procD` and `procI` are flat from date 0 to date 1, so "shrinks" would be
false of the very schedules below. -/
theorem aggregate_noninc_step (procs : List Process) (t : ℕ)
    (h : ∀ p ∈ procs, p (t + 1) ≤ p t) : aggregate procs (t + 1) ≤ aggregate procs t := by
  induction procs with
  | nil => exact le_refl 0
  | cons p ps ih =>
      have hp : p (t + 1) ≤ p t := h p (by simp)
      have hps : ∀ q ∈ ps, q (t + 1) ≤ q t := fun q hq => h q (by simp [hq])
      have hrec := ih hps
      rw [aggregate_cons, aggregate_cons]
      linarith

/-- The date-0 instance of `aggregate_noninc_step`, kept under the name the README uses. -/
theorem aggregate_noninc_of_processes_noninc (procs : List Process)
    (h : ∀ p ∈ procs, p 1 ≤ p 0) : aggregate procs 1 ≤ aggregate procs 0 :=
  aggregate_noninc_step procs 0 h

/-- **Only a process ramping up can make the aggregate need rise.** Contrapositive of the
proposition above, stated because it is the one that reads against Hayek: if the total call on the
fund is larger next date than this one, some process must be growing, which is what "a new process
has started" means inside a schedule. His statistic is the rate at which the need *decreases*; on an
economy where that has happened, the phrase "the rate at which the need decreases" stops
denoting -- the quantity itself does not vanish: `Econ/Pipeline.lean`'s
`need_decay_can_be_negative` proves it exists and is negative there, which is the signed reading
this corpus uses. -/
theorem rising_step_needs_a_ramping_process (procs : List Process) (t : ℕ)
    (h : aggregate procs t < aggregate procs (t + 1)) : ∃ p ∈ procs, p t < p (t + 1) := by
  by_contra hc
  push Not at hc
  have hle := aggregate_noninc_step procs t hc
  linarith

/-- The date-0 instance of `rising_step_needs_a_ramping_process`, kept under the name the
README and `docs/austrian-map.md` use. -/
theorem rising_aggregate_needs_a_ramping_process (procs : List Process)
    (h : aggregate procs 0 < aggregate procs 1) : ∃ p ∈ procs, p 0 < p 1 :=
  rising_step_needs_a_ramping_process procs 0 h

/-! ## Audit -/

#print axioms aggregate_cons
#print axioms aggregate_nil
#print axioms needA_is_three_processes
#print axioms decomposition_not_unique
#print axioms needC_is_three_processes
#print axioms three_process_buffer_covered
#print axioms three_process_missed_failure_fails
#print axioms aggregate_noninc_of_processes_noninc
#print axioms rising_aggregate_needs_a_ramping_process
#print axioms feasible_of_feasibleEveryDate
#print axioms window_misses_a_late_bill
#print axioms decompositions_differ
#print axioms aggregate_noninc_step
#print axioms rising_step_needs_a_ramping_process

end Econ.Processes
