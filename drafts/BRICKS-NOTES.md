# Bricks theorem: model notes and the witness (drafts, unendorsed)

Not in the build. Nothing here is a theorem yet; this is the pre-Lean stage of
`drafts/bricks.py` and `drafts/bricks_rate.py`, run with exact integer and `Fraction`
arithmetic. Source: Mises, *Human Action* ch. XX §6, quoted verbatim in
`docs/citations.md`.

## What the two scripts establish

1. **Halt iff infeasible** and **credit = the shortfall**, checked exhaustively over
   9,344 (plan, stock) instances: construction completes iff the cumulative input
   requirement is componentwise within the real stock, and the smallest uniform
   overestimate `eps` that makes an impossible plan look possible is
   `max_g (B_K)_g − S_g`. Zero counterexamples in the enumerated range.
2. **Later discovery sinks more.** Sunk goods are monotone in the discovery stage
   (worked instance: `((1,1)×4)` needing `(4,4)` against stock `(4,3)` stalls after
   stage 3, with sunk sequence `0,2,4,6`).
3. **A constant payoff makes "the boom destroys value" automatic and therefore
   worthless.** Fixed payoff ⇒ any unfinished plan loses to any finished one by
   construction. That was my first cut, it proved nothing about why a builder would
   choose the unfinishable blueprint, and it is why the rate channel exists.
4. **The rate channel does the work, and the witness is tiny.** One physical good
   (the stuff you burn while building), savings `S = 1`, two processes:

   | process | stages `K` | dated costs | payoff `V` | feasible at `S=1`? |
   |---|---|---|---|---|
   | A | 1 | `(1,)` | 1 | yes |
   | B | 2 | `(1,1)` | 3 | no, needs 2 |

   Present value at interest factor `R`: `PV(P,R) = V/R^K − Σ_k c_k/R^k`. Here
   `PV_A ≡ 0` for every `R` (break-even at all rates) and

   ```
   PV_B(R) = 3/R² − (1/R + 1/R²) = (2 − R)/R²
   ```

   so the two curves cross exactly once, at **`R* = 2`**. Below `R*` the
   money-deluded builder ranks B above A; above it, A above B. B is the blueprint the
   savings cannot finish, and at `S = 1` it stalls after stage 1 of 2 having burned the
   only unit there is.
5. **The two failures are one event.** The process the low rate selects is exactly the
   process the feasibility accounting halts. Selection failure and physical failure are
   not two axioms in this model; they are the same object read from the value side and
   the goods side.

## The honest scope, which the Lean file must carry

* **The illusion is load-bearing.** If the builder may only choose among *feasible*
  processes, the maximum is feasible by definition, at any rate. So a low interest rate
  does not cause a bust on its own; it matters because a credit system makes the nominal
  constraint non-binding, which lets him *start* what he cannot finish. Any formal
  statement must keep both parts, or it proves a trivial thing about discounting.
* `R* = V − c_K` in the two-stage, unit-cost case; whether a closed form exists in
  general, and whether the crossing is unique for arbitrary pairs, is **open here**. Our
  `Econ/Reswitching.lean` already proves affine cost differences cross once, so the
  uniqueness question has a known shape and a known limit.
* One homogeneous input good. Multi-good plans are in `bricks.py` (the bottleneck is
  `max` over goods); nothing here depends on there being only one, but the rate model is
  single-good and says so.
* Payoff `V` is exogenous data. That is doing real work in the witness (B is attractive
  because it pays 3), and a referee should treat "why is `V` what it is" as a modelling
  assumption, not a result.
* Nothing in this file is about the price level, and deliberately so: the Mises passage
  is about a plan being physically unattainable, not about prices rising.

## Next step

Write `Econ/Structure.lean` with four declarations: `pv_B_formula` (the closed form
above), `crossing_unique_at_two`, `boom_selects_infeasible` (an explicit `R < 2` rate
where the maximizer over all processes is the infeasible one), and
`illusion_necessary` (max over feasible processes is feasible, i.e. the rate alone does
not do it). Then the monotone-sunk-goods statement from `bricks.py` as a lemma on finite
sums. All four are finite arithmetic on rationals; none needs Perron-Frobenius.

Novelty is **not** claimed for the ABCT idea. It is claimed for the machine-checked
statement, and that claim waits on the survey currently running.
