/-
Copyright (c) 2026 Salt. All rights reserved.
Released under Apache 2.0 as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Hayek's fall-off test: when it works, and the buffer that breaks it

Source statement, verbatim (Hayek, *Prices and Production*, 2nd ed. 1935, "A Reply to a
Criticism" §II, printed p. 139; opened by me in
`~/.hermes/cache/scratch/hayek/pp.txt` lines 4788–4796, acquisition in `docs/citations.md` §4d):

> There is, therefore, at any moment, a maximum rate at which the rate of saving may fall off,
> without interfering with the new processes already started. It is only when the decrease in
> saving is faster than this rate, at which the need for capital for the purpose of completing
> processes under way decreases, that the incomplete structure cannot be completed and some of
> the investments made in the earlier stages have to be abandoned.

## What our own documentation got wrong first

Our `docs/austrian-map.md` promised this row was "a crisp iff-threshold over a finite completion
schedule". It is not. "It is **only when** the decrease ... is faster than this rate ... that the
incomplete structure cannot be completed" is an *only-when*: falling too fast is **necessary**
for failure. Hayek states no converse and no threshold formula. The iff was our inflation, and
this file records what actually holds instead.

## What the arithmetic says

Take one process winding down, with dated requirements `10, 6, 2` on its three live dates and
nothing after, and a fund that starts at `S₀` and falls at a constant rate `d`, so `S₀ - d·t` at
date `t`. Feasibility means the fund covers the requirement at every live date.

The requirements `10, 6, 2` are **our numerals, not Hayek's**: they appear nowhere in the Appendix
(a word-boundary search over pp. 131–148 finds only paragraph markers and "thesis number 10"), and
they are deliberately an **arithmetic progression** — a degenerate choice. The "switch at the tight
budget" reading is special to that coincidence: `dmax`'s binding arm changes where the two arms tie
(at `S₀ = 10 = a₀` exactly when the bills are an AP), so a decelerating or accelerating schedule
moves or removes the switch. Treat that reading as an artifact of this schedule, not a theorem.

- **At a tight budget his statistic is right.** With `S₀ = 10` the maximum sustainable fall-off is
  `4`, and that is exactly the rate at which the pipeline's own need is currently falling
  (`10 - 6`). Under tightness the instantaneous reading and the true maximum coincide.
- **With a buffer it is wrong.** With `S₀ = 12` the maximum sustainable fall-off is `5`, which
  *exceeds* the current decay rate of the need. So a fall-off of `5` — faster than the need is
  falling, which on Hayek's instantaneous test should mean trouble — leaves every live date
  covered: `12 ≥ 10`, `7 ≥ 6`, `2 ≥ 2`. His test would forecast failure where the pipeline
  completes.
- **Why (stated as what is actually proved).** `dmax S₀ = min (S₀-6) ((S₀-2)/2)` is evaluated at
  two budgets: `dmax 10 = 4` (where the two arms `S₀-6` and `(S₀-2)/2` are **equal** — the budget
  that ties them) and `dmax 12 = 5` (where the later-date arm `(S₀-2)/2` governs). The file does
  **not** prove a general "which arm binds, and where they cross" theorem over all `S₀`, and where
  the crossing sits depends on the chosen schedule `10,6,2`; it is an arithmetic progression, so the
  "crossing at the tight budget" is a feature of this schedule, not a Hayekian law. What is proved
  is the *consequence* at the two sampled budgets: the one-period decay statistic reads 4, which
  equals the true maximum at `S₀ = 10` and **understates** it at `S₀ = 12`.
- **And the phrase itself is treacherous.** Add one process that *starts* at date 1 and the
  aggregate need goes `10 → 11`: it rises. "The rate at which the need for capital decreases" is
  then negative, so "saving falls faster than the need decreases" is satisfied by every positive
  fall-off and discriminates nothing.

## What is NOT claimed

- **The level comparison is a definition here, not a theorem.** "The pipeline completes iff the
  fund covers the requirement at every live date" is how `covers` is defined; the modelling
  bridge from "the fund covers the requirement" to "the process is completed" is an assumption
  of this file, and calling a definition an iff-result is exactly the move we have been removing
  elsewhere.
- **No post-completion dates are required to be funded.** This is a real modelling fork, so it
  is named rather than buried: the process ends after date 2, and date 3 presents no requirement.
  If instead the fund were required to stay nonnegative after completion, the buffer example
  changes: at `S₀ = 12` the tail requirement would itself be unfunded. We did **not** formalize
  that counterfactual, and an off-file check (reviewer `deleg_0587b9b9`, `Avail.lean`) found it is
  **not** a clean rescue of Hayek — requiring nonnegativity through date 3 makes the sustainable
  maximum `10/3 < 4`, which is *wrong at the tight budget* (too strict there), and requiring it
  forever makes the sustainable maximum `0` at every budget. So the fork changes *which* budgets
  misfire, not whether the one-period statistic misfires anywhere. The buffer's force depends on
  reading "interfering with the new processes already started" as being about the pipeline's own
  live dates, which is what the sentence says.
- **`S₀ - d·t` is a linear extrapolation of a fall-off, not a saving path**, and nothing here is
  an agent, a price, a bank, or a belief. No interest rate appears. The claims are about a
  schedule of dated requirements and a schedule of dated funds.
- One winding-down process plus one starting process is the whole apparatus. Hayek's "structure"
  of many overlapping stages is not modelled; this is a deliberately small object on which his
  stated test can be evaluated and shown to be sensitive to the budget level. We do not claim it is
  the *smallest* such object — with two dated bills the sensitivity already appears.
-/

public section

namespace Econ.Pipeline

/-- The dated capital requirement of one process winding down: due `10` now, `6` next period,
`2` the period after, and nothing thereafter because it is finished. -/
@[expose] def needA : ℕ → ℝ
  | 0 => 10
  | 1 => 6
  | 2 => 2
  | _ => 0

/-- A second process, this one **starting** at date 1 with a requirement of `5`. -/
@[expose] def needB : ℕ → ℝ
  | 1 => 5
  | 2 => 2
  | _ => 0

/-- A fund that begins at `S₀` and falls off at a constant rate `d` per period. Used only to
state what `covers` expands to; the feasibility predicate below spells the dates out, because a
`fund` call with a numeral date buries which date binds and costs extra defeq fights. -/
def fund (S₀ d : ℝ) (t : ℕ) : ℝ := S₀ - d * t

/-- **Feasibility.** The fund covers the requirement at each of the three live dates: date `t`
has `S₀ - d·t` available. Written as three named clauses rather than a binder because the dates
are the object of study and a binder hides which one binds. -/
def covers (S₀ d : ℝ) : Prop :=
  needA 0 ≤ S₀ ∧ needA 1 ≤ S₀ - d ∧ needA 2 ≤ S₀ - 2 * d

/-- **The maximum sustainable fall-off** at budget `S₀`, defined as the smaller of the two
allowances the two later dates permit. **It is the largest covering rate only when `10 ≤ S₀`**,
i.e. only when the first date is coverable at all. Below that the feasible set is empty and no
maximum exists; `dmax 5 = -1` is then a number naming nothing (a *negative* fall-off), which is
why every "maximum" claim here is guarded by `10 ≤ S₀`. `covers_iff` states the exact domain. -/
noncomputable def dmax (S₀ : ℝ) : ℝ := min (S₀ - 6) ((S₀ - 2) / 2)

/-! ## The buffer: a faster fall-off that starves nothing -/

/-- **A fall-off faster than the *instantaneous* need-decay that starves nothing.** The need's
own decay over the coming period is `10 - 6 = 4`; the fund falls at `5` and every live date is
covered. What this refutes is Hayek's **identification** — that the maximum safe fall-off *is*
the rate at which the completion-need is falling (`4`) — since here the true maximum is `5`. It
does **not** refute the literal only-when sentence (falling too fast is *necessary* for failure),
which this file neither states nor denies: a fall-off above the *true* maximum still fails, by
`not_feasible_above_sustainable`. Hayek's own §II puts a buffer inside his baseline ("part of the
fund available will be used to start new processes", p. 139), so the case is not exotic to him. -/
theorem falloff_faster_than_need_decay_covers :
    needA 0 - needA 1 < (5 : ℝ) ∧ covers 12 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (10 : ℝ) - 6 < 5
    norm_num
  · show (10 : ℝ) ≤ 12
    norm_num
  · show (6 : ℝ) ≤ 12 - 5
    norm_num
  · show (2 : ℝ) ≤ 12 - 2 * 5
    norm_num

/-- The same fact read the other way: the sustainable rate with a buffer is **above** the
instantaneous decay rate of the need, so exceeding that decay rate is not the injury. -/
theorem buffered_sustainable_exceeds_instantaneous_decay :
    needA 0 - needA 1 < dmax 12 := by
  show (10 : ℝ) - 6 < min (12 - 6) ((12 - 2) / 2)
  norm_num

/-- **At a tight budget the two coincide.** With `S₀ = 10` the maximum sustainable fall-off is
exactly the rate at which the need is currently falling (`min 4 4 = 4`; the two arms tie). This is
Hayek's claim holding at one budget in this schedule. The companion below shows it *understating*
the true maximum at `S₀ = 12`; we do not prove it holds at `S₀ = 10` and fails at every other
budget — that uniqueness would need a general theorem over `S₀` this file does not state. -/
theorem tight_sustainable_is_instantaneous_decay :
    dmax 10 = needA 0 - needA 1 := by
  show min (10 - 6) ((10 - 2) / 2) = (10 : ℝ) - 6
  norm_num

/-! ## The maximum is attainable and maximal; `dmax` at two budgets -/

/-- The sustainable rate is attainable: at `dmax S₀` every live date is covered, provided the
budget was enough for the first date at all. -/
theorem feasible_at_sustainable (S₀ : ℝ) (hle : (10 : ℝ) ≤ S₀) : covers S₀ (dmax S₀) := by
  have hle' : needA 0 ≤ S₀ := by show (10 : ℝ) ≤ S₀; exact hle
  refine ⟨hle', ?_, ?_⟩
  · show (6 : ℝ) ≤ S₀ - dmax S₀
    have : dmax S₀ ≤ S₀ - 6 := min_le_left _ _
    linarith
  · show (2 : ℝ) ≤ S₀ - 2 * dmax S₀
    have h : dmax S₀ ≤ (S₀ - 2) / 2 := min_le_right _ _
    linarith

/-- And nothing above the maximum is attainable: exceeding it uncovers one of the two later
dates. The bound holds for **every** `S₀`, not only on the `10 ≤ S₀` domain where `dmax` is a
genuine maximum (the earlier version carried a `10 ≤ S₀` hypothesis this proof never used).
With `feasible_at_sustainable` it makes `dmax` the maximum in the literal sense on that domain,
so the "maximum rate" in Hayek's sentence is a defined object rather than a promise. -/
theorem not_feasible_above_sustainable (S₀ d : ℝ)
    (hd : dmax S₀ < d) : ¬ covers S₀ d := by
  rintro ⟨-, h1, h2⟩
  rw [show needA 1 = (6 : ℝ) from rfl] at h1
  rw [show needA 2 = (2 : ℝ) from rfl] at h2
  have hcase : (S₀ - 6 : ℝ) < d ∨ ((S₀ - 2) / 2 : ℝ) < d := min_lt_iff.mp hd
  cases hcase with
  | inl h => linarith
  | inr h => linarith

/-- **The general fact the whole file runs on**, and the one the two half-theorems split apart:
the fund covers the pipeline **exactly when** the budget reaches the first date and the fall-off
is at most `dmax S₀`. Below `S₀ = 10` the feasible set is empty (date 0 fails) — the caveat
`dmax`'s docstring flags; at or above it the feasible set is the half-line `(-∞, dmax S₀]`, whose
endpoint rises with the budget. This is what turns the `S₀ = 12`, `d = 5` buffer above from a
checked triple into an instance, and what makes the knife-edge visible: the binding arm of `dmax`
changes exactly where the two arms tie, at `S₀ = 10`. -/
theorem covers_iff (S₀ d : ℝ) : covers S₀ d ↔ ((10 : ℝ) ≤ S₀ ∧ d ≤ dmax S₀) := by
  constructor
  · intro h
    rw [covers] at h
    obtain ⟨h0, h1, h2⟩ := h
    have h1' : (6 : ℝ) ≤ S₀ - d := h1
    have h2' : (2 : ℝ) ≤ S₀ - 2 * d := h2
    exact ⟨h0, le_min (by linarith) (by linarith)⟩
  · rintro ⟨hle, hd⟩
    have hA : d ≤ S₀ - 6 := le_trans hd (min_le_left _ _)
    have hB : d ≤ (S₀ - 2) / 2 := le_trans hd (min_le_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · show (10 : ℝ) ≤ S₀; exact hle
    · show (6 : ℝ) ≤ S₀ - d; linarith
    · show (2 : ℝ) ≤ S₀ - 2 * d; linarith

/-- Downward closure of the feasible set: any slower fall-off than the maximum also covers,
given the budget reaches the first date. -/
theorem downward_closed (S₀ d : ℝ) (hle : (10 : ℝ) ≤ S₀) (hd : d ≤ dmax S₀) :
    covers S₀ d := (covers_iff S₀ d).mpr ⟨hle, hd⟩

/-- **`dmax` at two budgets.** Two point evaluations, nothing more: at the tight budget `S₀ = 10`
the two arms of the minimum are equal (`10-6 = 4 = (10-2)/2`, so there is no unique "binding date"
there — it is a tie), and at `S₀ = 12` the later-date arm `(S₀-2)/2 = 5` is the smaller of
`min 6 5`. This is *not* a proof that the binding date "switches" at 10 for all schedules; it is
the value of `dmax` at the two budgets the surrounding results use. -/
theorem dmax_at_two_budgets :
    dmax 10 = (10 : ℝ) - 6 ∧ dmax 12 = ((12 : ℝ) - 2) / 2 := by
  refine ⟨?_, ?_⟩
  · show min (10 - 6) ((10 - 2) / 2) = 10 - 6
    norm_num
  · show min (12 - 6) ((12 - 2) / 2) = (12 - 2) / 2
    norm_num

/-! ## And the phrase "the rate at which the need decreases" -/

/-- With a process starting at date 1, aggregate need **rises**: `10 → 11`. Note the scope: this
is about the *need statistic* (`needA + needB`); `needB` never enters `covers`, so the feasibility
results above run on `needA` alone. The two halves talk about different objects on purpose. -/
theorem aggregate_need_rises_when_a_process_starts :
    needA 0 + needB 0 = (10 : ℝ) ∧ needA 1 + needB 1 = 11 := by
  refine ⟨?_, ?_⟩
  · show (10 : ℝ) + 0 = 10
    norm_num
  · show (6 : ℝ) + 5 = 11
    norm_num

/-- So "the rate at which the need for capital decreases" is negative for this schedule, which is
the sense in which Hayek's statistic is not a property of the structure at a moment but of a
choice about which dates to look at. -/
theorem need_decay_can_be_negative :
    (needA 0 + needB 0) - (needA 1 + needB 1) < (0 : ℝ) := by
  norm_num [needA, needB]

/-! ## The pincer's other half: the instantaneous reading also MISSES a failure -/

/-- A third winding schedule, deliberately **not** an arithmetic progression: bills `10, 6, 3`.
Used only to place the "at any moment" reading of *this rate* on the wrong side of a failure too. -/
@[expose] def needC : ℕ → ℝ
  | 0 => 10
  | 1 => 6
  | 2 => 3
  | _ => 0

/-- Feasibility against the `needC` schedule (same shape as `covers`, different requirements). -/
def coversC (S₀ d : ℝ) : Prop :=
  needC 0 ≤ S₀ ∧ needC 1 ≤ S₀ - d ∧ needC 2 ≤ S₀ - 2 * d

/-- **A failure the instantaneous reading misses.** Over the coming period the need falls
`10 - 6 = 4`, so Hayek's "at any moment" reading of *this rate* is `4`. A fund starting at `10`
and falling at `3.9` is *slower* than that — his test registers no fall-off "faster than this
rate," hence no danger. Yet it fails: at date 2 only `10 - 2·3.9 = 2.2` is left against a bill of
`3`. This is the false-negative counterpart to the buffer's false-positive (`falloff_...`). Read
as the instantaneous decay of the need, "only when the fall-off is faster than this rate does the
structure fail" is wrong in **both** directions: too strict under slack, too lax here. It is
exactly right if "this rate" instead means the true maximum `min (10-6) ((10-3)/2) = 3.5` — but
that is not a quantity a banker can read off "at any moment," which is the whole force of his
phrasing. -/
theorem instantaneous_reading_misses_a_failure :
    ((3.9 : ℝ) ≤ needC 0 - needC 1) ∧ ¬ coversC 10 3.9 := by
  refine ⟨?_, ?_⟩
  · show (3.9 : ℝ) ≤ (10 : ℝ) - 6
    norm_num
  · intro h
    rcases h with ⟨-, -, h2⟩
    rw [show needC 2 = (3 : ℝ) from rfl,
        show (10 : ℝ) - 2 * 3.9 = 2.2 from by norm_num] at h2
    exact (by norm_num : ¬ ((3 : ℝ) ≤ 2.2)) h2

/-- The chosen counterfactual arm, stated: the winding-down process presents no requirement after
date 2, so `needA 3` unfolds to `0` (this is a definitional unfolding, `rfl`, not a finding).
Flagging how little it carries: the schedule's post-completion value reaches no other theorem
here — setting the wildcard to any nonzero constant leaves every substantive result compiling —
so the apparatus is blind to dates past 2, and the "through date 3" fork is a modelling choice,
not something the results depend on. -/
theorem nothing_is_due_after_completion : needA 3 = (0 : ℝ) := rfl

/-! ## Audit -/

#print axioms falloff_faster_than_need_decay_covers
#print axioms buffered_sustainable_exceeds_instantaneous_decay
#print axioms tight_sustainable_is_instantaneous_decay
#print axioms feasible_at_sustainable
#print axioms not_feasible_above_sustainable
#print axioms covers_iff
#print axioms downward_closed
#print axioms dmax_at_two_budgets
#print axioms aggregate_need_rises_when_a_process_starts
#print axioms need_decay_can_be_negative
#print axioms nothing_is_due_after_completion
#print axioms instantaneous_reading_misses_a_failure

end Econ.Pipeline
