# Verified economics: machine-checked results in Lean 4

[![Lean Action CI](https://github.com/Salt-555/verified-economics/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Salt-555/verified-economics/actions/workflows/lean_action_ci.yml)

One hundred and ninety-six theorems about how trade, prices, money and capital work, each one checked by
a proof assistant rather than by a human reading a proof. The interesting part is
not that a computer helped. It is that the claims below are no longer opinions
about what a model says — they are theorems, and you can verify every one of them
on your own laptop ([instructions below](#check-it-yourself-rather-than-trusting-us)).
<!-- theorem-count: 196 -->

**Everything on this page is navigable, and nothing above a grey fold-out bar
contains an equation.** The fold-outs hold the exact formal statements and the
axioms each one rests on, for readers who want them.

## Contents

- [Start here: what this is](#start-here-what-this-is)
- [The results, at a glance](#the-results-at-a-glance)
  - [1. Better at everything, still needs to trade](#1-better-at-everything-still-needs-to-trade)
  - [2. The interest rate is not a dial](#2-the-interest-rate-is-not-a-dial)
  - [3. You cannot design your way out of prices](#3-you-cannot-design-your-way-out-of-prices)
  - [4. Barter contains no money](#4-barter-contains-no-money)
  - [5. Cheap money buys a house that cannot be finished](#5-cheap-money-buys-a-house-that-cannot-be-finished)
  - [6. The demand curve has to slope down, until it is allowed to](#6-the-demand-curve-has-to-slope-down-until-it-is-allowed-to)
  - [7. Many sound plans that fail only when added together](#7-many-sound-plans-that-fail-only-when-added-together)
  - [8. The same amount of money, spent in the wrong order](#8-the-same-amount-of-money-spent-in-the-wrong-order)
  - [9. Hayek's fall-off test, and the buffer that breaks it](#9-hayeks-fall-off-test-and-the-buffer-that-breaks-it)
  - [10. One fund, several processes: what a structure is, and what the sum hides](#10-one-fund-several-processes-what-a-structure-is-and-what-the-sum-hides)
  - [11. One ruler, two scarce things: why a labour-time ledger cannot work](#11-one-ruler-two-scarce-things-why-a-labour-time-ledger-cannot-work)
  - [12. Counting the same surplus three times](#12-counting-the-same-surplus-three-times)
  - [13. The least important use sets the price of every unit](#13-the-least-important-use-sets-the-price-of-every-unit)
  - [14. Every bill paid in full: Wieser's system of imputation](#14-every-bill-paid-in-full-wiesers-system-of-imputation)
  - [15. How many bits must an efficient protocol carry](#15-how-many-bits-must-an-efficient-protocol-carry)
  - [16. Every finite zero-sum game has a saddle point in mixed strategies](#16-every-finite-zero-sum-game-has-a-saddle-point-in-mixed-strategies)
- [The whole Austrian program, claim by claim](#the-whole-austrian-program-claim-by-claim)
- [What is not proved, said plainly](#what-is-not-proved-said-plainly)
- [Two honesty rules, enforced by machinery](#two-honesty-rules-enforced-by-machinery)
- [What we are working on next](#what-we-are-working-on-next)
- [The tools we chose not to build](#the-tools-we-chose-not-to-build)
- [Check it yourself rather than trusting us](#check-it-yourself-rather-than-trusting-us)
- [Our mistakes, left in on purpose](#our-mistakes-left-in-on-purpose)
- [Layout](#layout)
- [License and citing](#license-and-citing)

## Start here: what this is

Economics argues in words, and words let the same theorem mean something slightly
different on every page it appears on. This repository is a method for closing that
gap. A claim is written down in a formal language and handed to a proof assistant,
which checks the proof against the rules of logic, line by line. If it accepts a
theorem, the theorem follows from its stated assumptions with no gaps, no "it can be
shown", and no appeal to intuition. Everything here rests on three standard logical
building blocks and nothing else: no hidden assumption, no placeholder steps.

The output is a claim sorted into one of six statuses — proved here, provable but not
yet done, an identity, empirical, refuted or dissolved, or blocked on a missing piece
of library. What the repo offers is the method that sorts them; the theorems are the
evidence the method works. The standard does not vary by school: the same checker, the
same honesty rules, the same gate. A claim that fails is recorded as refuted or
dissolved, with the defeat named and the correction kept rather than deleted.

A proof assistant does not make an economics claim true. It makes it impossible to be
vague. Several famous arguments turn out, when you write down what they actually say,
to be saying something different from what everybody remembered — and that is the
interesting part of this repository, documented rather than hidden. The method is a
starting point rather than a finished ledger. Once a claim is precise enough to check,
the same machinery can surface the next question — what a model implies that nobody
has stated, what a counterexample refutes, what two schools actually disagree about —
and test it the same way. Building that generative step is where the work is heading;
the results below are where it has reached.

## The results, at a glance

| | The claim | Status | Formalized in |
|---|---|---|---|
| [1](#1-better-at-everything-still-needs-to-trade) | Ricardo's comparative advantage does not need money prices to be true | proved | `Econ/Ricardo.lean` (11) |
| [2](#2-the-interest-rate-is-not-a-dial) | Reswitching: the interest rate is not a dial that reads off capital scarcity | proved | `Econ/Reswitching.lean` (14) |
| [3](#3-you-cannot-design-your-way-out-of-prices) | Any procedure that allocates efficiently is already speaking in prices | proved, **both directions** | `Econ/Prices.lean` (12) |
| [4](#4-barter-contains-no-money) | A barter economy contains no medium of exchange | definitions and the counting part proved | `Econ/Medium.lean` (6) |
| [5](#5-cheap-money-buys-a-house-that-cannot-be-finished) | Below a threshold interest rate, the best-looking plan is the one the economy's savings cannot finish | proved, with the threshold computed | `Econ/Structure.lean` (20) |
| [6](#6-the-demand-curve-has-to-slope-down-until-it-is-allowed-to) | A demand curve that must slope downward, and exactly what it takes to make it slope downward | the one-unit case proved from almost nothing; the many-unit case shown to need a value scale, which closes the gap — a claim we first got backwards and then corrected | `Econ/Demand.lean` (23) |
| [7](#7-many-sound-plans-that-fail-only-when-added-together) | Plans can be jointly impossible while every one of them is individually sound — the part of the boom story that is arithmetic | proved, with witnesses | `Econ/Aggregate.lean` (6) |
| [8](#8-the-same-amount-of-money-spent-in-the-wrong-order) | Spending the right amount at the wrong time: equal totals, opposite fates | proved; the general negative (any total-only test is blind) is a theorem | `Econ/Shape.lean` (6) |
| [9](#9-hayeks-fall-off-test-and-the-buffer-that-breaks-it) | A one-period test for whether saving is falling too fast: correct at a tight budget, wrong the moment there is slack — and wrong in the other direction too | proved both ways, with the exact budgets where it flips | `Econ/Pipeline.lean` (12) |
| [10](#10-one-fund-several-processes-what-a-structure-is-and-what-the-sum-hides) | What several processes demand together, and the one thing that can make a total need rise, at any date and not just the first | proved; both of section 9's counterexamples shown to be sums of ordinary processes, and the horizon our own test reads is named as a limitation | `Econ/Processes.lean` (14) |
| [11](#11-one-ruler-two-scarce-things-why-a-labour-time-ledger-cannot-work) | A score built on one factor cannot decide executability when another factor is scarce — and can when it is absent | proved, with Mises's own P/Q numbers, the exact condition stated as an if and only if, and the rent his example turns out to need | `Econ/Calculation.lean` (11) |
| [12](#12-counting-the-same-surplus-three-times) | Valuing each cooperating thing by what losing it would cost overstates the whole by (n − 1) copies of the surplus, and how much has to survive a breakage for the over-count to stop is an exact condition | proved, in Wieser's own numbers (his 12 against a return of 10), with the exact condition for when the method is right, and with the assumption it rests on made a variable: let one unit survive each breakage and his own numbers land at 9, below the return | `Econ/LossImputation.lean` (19) |
| [13](#13-the-least-important-use-sets-the-price-of-every-unit) | What a unit of a stock is worth is set by its least important use — and the numbers used to describe importance cannot change the answer | proved on Menger's own example: his four quoted values (7 units → 4, 5 → 6, 3 → 8, 1 → 10) come out of one definition rather than four stipulations, plus the exact point where a good stops being scarce | `Econ/MarginalValue.lean` (10) |
| [14](#14-every-bill-paid-in-full-wiesers-system-of-imputation) | Pricing several cooperating things at once: the bills come to exactly the product's value, and one set of numbers is the only one that can | proved on Wieser's own three equations and his own answer (40, 60, 70), with the one-equation case that does not determine anything | `Econ/ImputationSystem.lean` (4) |
| [15](#15-how-many-bits-must-an-efficient-protocol-carry) | How much information an efficient protocol must carry: the bit-cost lower bound behind result 3 | proved for the finite (bit) branch, over distinct per-agent types, with the normalization a named hypothesis; the dimension branch stays open | `Econ/PriceBits.lean` (11) |
| [16](#16-every-finite-zero-sum-game-has-a-saddle-point-in-mixed-strategies) | Von Neumann's minimax theorem: every finite two-player zero-sum game has a saddle point in mixed strategies | proved; the theorem is classical (1928), the contribution is the machine-checked certificate and a simplex that fits Sion's API | `Econ/Minimax.lean` (14) |
| — | "Debt can outgrow the income that services it, so it must eventually fail" | **assertion withdrawn**; model kept and quarantined | `drafts/DebtBands.lean` |

## 1. Better at everything, still needs to trade

Suppose one producer is absolutely better than another at making both goods. The
naive conclusion is that the worse producer has nothing to offer. The theorem says
otherwise, and says exactly when: what matters is not who is cheaper but who is
*relatively* cheaper. Trade can make both better off even when one of them beats
the other at everything, and the boundary between "can" and "cannot" is arithmetic
you can compute.

This is David Ricardo's comparative advantage from 1817, usually presented with a
story about cloth and wine plus a hand-wave about "opportunity cost". Here the
reasoning is exact and the conditions are written down rather than implied.

<details>
<summary><b>Exact statement and axioms (11 results)</b></summary>

`mutualUnattainability` is the headline: for positive labour coefficients and any
terms of trade `t` strictly between the two autarky cost ratios
(`a₁C / a₁W < t < a₂C / a₂W`), *neither* country can produce the bundle it ends up
holding at home with the labour it contributed. Both strictly gain, and no price
level, exchange rate, or labour theory of value appears in the statement.

`ricardo_reallocation` runs the example Ricardo gives in his own words in Chapter VII
(England: cloth 100 men-year, wine 120; Portugal: cloth 90, wine 80 — the sentences
are quoted verbatim in `docs/citations.md`, which records that we read the 1817 text
through a mirror rather than a scan): England moves 10 man-years out of
wine into cloth, Portugal moves 9 man-years out of cloth into wine, world cloth is
unchanged, world wine strictly rises. `reversed_tech_trade_attainable` and
`reversed_tech_ratio_fails` are negative controls: reverse the technology and the
traded bundle becomes plainly attainable at home, so the cost-ratio hypothesis is
load-bearing and the theorem is not quietly true for any data.

Axiom set of every declaration: `propext, Classical.choice, Quot.sound` — the
ordinary background of mathlib, with nothing economics-specific smuggled in.

File: [`Econ/Ricardo.lean`](Econ/Ricardo.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
theorem labourSaving {a₁C a₁W a₂C a₂W : ℝ}
    (h₁C : 0 < a₁C) (h₁W : 0 < a₁W) (h₂C : 0 < a₂C) (h₂W : 0 < a₂W)
    (h_ca : a₁C * a₂W < a₂C * a₁W)
    (δ : ℝ) (hδ : 0 < δ) :
    δ / a₁C - (δ * a₂C / a₁C) / a₂C = 0 ∧
    0 < -δ / a₁W + (δ * a₂C / a₁C) / a₂W

theorem england_bundle_unattainable {a₁C a₁W : ℝ} (h₁W : 0 < a₁W)
    (Q x t : ℝ) (hx : 0 < x)
    (ht : a₁C / a₁W < t) :
    ¬ (a₁C * (Q - x) + a₁W * (t * x) ≤ a₁C * Q)

theorem portugal_bundle_unattainable {a₂C a₂W : ℝ} (h₂W : 0 < a₂W)
    (R z t : ℝ) (hz : 0 < z)
    (ht : t < a₂C / a₂W) :
    ¬ (a₂C * z + a₂W * (R - t * z) ≤ a₂W * R)

theorem interval_nonempty {a₁C a₁W a₂C a₂W : ℝ}
    (h₁W : 0 < a₁W) (h₂W : 0 < a₂W)
    (h_ca : a₁C * a₂W < a₂C * a₁W) :
    a₁C / a₁W < a₂C / a₂W

theorem mutualUnattainability {a₁C a₁W a₂C a₂W : ℝ}
    (h₁W : 0 < a₁W) (h₂W : 0 < a₂W)
    (Q R x z t : ℝ) (hx : 0 < x) (hz : 0 < z)
    (ht₁ : a₁C / a₁W < t) (ht₂ : t < a₂C / a₂W) :
    ¬ (a₁C * (Q - x) + a₁W * (t * x) ≤ a₁C * Q) ∧
    ¬ (a₂C * z + a₂W * (R - t * z) ≤ a₂W * R)

theorem ricardo_ca : (100 : ℝ) * 80 < 90 * 120

theorem ricardo_one_for_one_inside :
    (100 : ℝ) / 120 < (1 : ℝ) ∧ (1 : ℝ) < (90 : ℝ) / 80

theorem ricardo_traded_bundles_unattainable (Q R x z : ℝ) (hx : 0 < x) (hz : 0 < z) :
    ¬ ((100 : ℝ) * (Q - x) + 120 * (1 * x) ≤ 100 * Q) ∧
    ¬ ((90 : ℝ) * z + 80 * (R - 1 * z) ≤ 80 * R)

theorem ricardo_reallocation :
    (10 : ℝ) / 100 - (10 * 90 / 100) / 90 = 0 ∧
    0 < -(10 : ℝ) / 120 + (10 * 90 / 100) / 80

theorem reversed_tech_trade_attainable (Q x : ℝ) (hx : 0 ≤ x) :
    (120 : ℝ) * (Q - x) + 100 * (1 * x) ≤ 120 * Q

theorem reversed_tech_ratio_fails : ¬ ((120 : ℝ) / 100 < (1 : ℝ))
```
</details>

## 2. The interest rate is not a dial

This result responds to the Cambridge capital controversy of the 1960s, between
Cambridge, England and Cambridge, Massachusetts. The claim it addresses is one
economists state often:
capital is scarcer when the interest rate is high, and a lower interest rate
makes producers switch to more capital-intensive methods.

The theorem here proves the failure mode, called **reswitching**. A production
technique can be the cheapest choice at a low interest rate, get beaten by
another technique in the middle range, and then become the cheapest choice *again*
at a high rate. So the neat story — one number measuring one physical scarcity,
steering technique choice smoothly — cannot be right in general. Not "has
exceptions". Impossible as a general statement, and here is a case you can
compute.

What makes this worth a machine: the original dispute rested on treating "the
amount of capital" as a single measurable quantity, which is the assumption at
issue. Nothing in this file is permitted to use an
aggregate capital quantity at all.

<details>
<summary><b>Exact statement and axioms (14 results)</b></summary>

File: [`Econ/Reswitching.lean`](Econ/Reswitching.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

`reswitching` is the whole result in one line, on two techniques with integer
coefficients and no plotting anywhere:

```lean
def unitCost (a₁ a₂ a₃ R : ℝ) : ℝ := a₁ * R + a₂ * R ^ 2 + a₃ * R ^ 3

abbrev pA (R : ℝ) : ℝ := unitCost 2 7 1 R

abbrev pB (R : ℝ) : ℝ := unitCost 8 2 2 R

theorem costDiff_factorises (R : ℝ) :
    pA R - pB R = -(R * ((R - 2) * (R - 3)))

theorem switch_points_independent_of_wage (w : ℝ) (hw : 0 < w) (R : ℝ) :
    w * pA R < w * pB R ↔ pA R < pB R

theorem A_cheaper_at_zero_interest : pA 1 < pB 1

theorem A_cheaper_below_first_switch (R : ℝ) (hR : (1 : ℝ) ≤ R) (h : R < 2) :
    pA R < pB R

theorem B_cheaper_between_switches (R : ℝ) (h₂ : (2 : ℝ) < R) (h₃ : R < 3) :
    pB R < pA R

theorem A_cheaper_above_second_switch (R : ℝ) (h : (3 : ℝ) < R) : pA R < pB R

theorem reswitching :
    pA (3 / 2) < pB (3 / 2) ∧ pB (5 / 2) < pA (5 / 2) ∧ pA 4 < pB 4

theorem switch_iff (R : ℝ) (hR : (1 : ℝ) ≤ R) : pA R = pB R ↔ R = 2 ∨ R = 3

theorem quad_not_three_roots (c₀ c₁ c₂ : ℝ)
    (hne : ¬(c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0)) (R₁ R₂ R₃ : ℝ)
    (h₁ : c₀ + c₁ * R₁ + c₂ * R₁ ^ 2 = 0)
    (h₂ : c₀ + c₁ * R₂ + c₂ * R₂ ^ 2 = 0)
    (h₃ : c₀ + c₁ * R₃ + c₂ * R₃ ^ 2 = 0) :
    R₁ = R₂ ∨ R₂ = R₃ ∨ R₁ = R₃

theorem at_most_two_switch_points (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hne : ¬(a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃))
    (R₁ R₂ R₃ : ℝ) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (h₁ : unitCost a₁ a₂ a₃ R₁ = unitCost b₁ b₂ b₃ R₁)
    (h₂ : unitCost a₁ a₂ a₃ R₂ = unitCost b₁ b₂ b₃ R₂)
    (h₃ : unitCost a₁ a₂ a₃ R₃ = unitCost b₁ b₂ b₃ R₃) :
    R₁ = R₂ ∨ R₂ = R₃ ∨ R₁ = R₃

noncomputable def duration (a₁ a₂ a₃ R : ℝ) : ℝ :=
  (a₁ * R + 2 * (a₂ * R ^ 2) + 3 * (a₃ * R ^ 3)) / (a₁ * R + a₂ * R ^ 2 + a₃ * R ^ 3)

theorem duration_first_switch : duration 2 7 1 2 > duration 8 2 2 2

theorem duration_second_switch : duration 2 7 1 3 < duration 8 2 2 3

def simpleCost (a₁ a₂ a₃ r : ℝ) : ℝ :=
  a₁ * (1 + r) + a₂ * (1 + 2 * r) + a₃ * (1 + 3 * r)

theorem affine_one_crossing_only (c₀ c₁ r₁ r₂ r₃ : ℝ)
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hneg₁ : c₀ + c₁ * r₁ < 0) (hneg₃ : c₀ + c₁ * r₃ < 0) (hpos₂ : 0 < c₀ + c₁ * r₂) :
    False

theorem no_reswitching_under_simple_interest
    (a₁ a₂ a₃ b₁ b₂ b₃ r₁ r₂ r₃ : ℝ)
    (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃)
    (hA : simpleCost a₁ a₂ a₃ r₁ < simpleCost b₁ b₂ b₃ r₁)
    (hB : simpleCost b₁ b₂ b₃ r₂ < simpleCost a₁ a₂ a₃ r₂)
    (hA' : simpleCost a₁ a₂ a₃ r₃ < simpleCost b₁ b₂ b₃ r₃) : False
```

Technique A is cheaper at rate `3/2`, loses at `5/2`, and wins again at `4`. The
cost function is a dated-labour model with compound interest and the wage normalized
to one, `unitCost a₁ a₂ a₃ R = a₁R + a₂R² + a₃R³`; the coefficient pairs `(2,7,1)`
and `(8,2,2)` are Fratini's footnote 6 (MPRA Paper 87306, June 2018), which we opened
— and he attributes similar examples to Samuelson (1966) and Harcourt (1972), neither
of which we opened, so we cite him and not them.

`costDiff_factorises` explains why by factoring the cost gap,
`pA R - pB R = -(R · (R - 2) · (R - 3))`, and `switch_iff` pins the switch points to
exactly `2` and `3`. `at_most_two_switch_points` and `quad_not_three_roots` are a
housekeeping result, labelled as such in our ledger: the "at most two crossings"
bound is inside Fratini's own sentence, and what we added was to state its
hypotheses explicitly for arbitrary coefficients.

The refinement we added ourselves, with no counterpart in any source we read:
`affine_one_crossing_only` and
`no_reswitching_under_simple_interest` prove that under **simple** interest the cost
difference is affine, so two techniques cross at most once and reswitching cannot
occur. Reswitching is therefore a property of compounding, not of capital: read the
two results together and the coefficients are not what does the work.

Axiom set: `propext, Classical.choice, Quot.sound`.
</details>

## 3. You cannot design your way out of prices

The main result, and the reason this repository exists. Proposition 1 of Nisan &
Segal, *"The communication requirements of efficient allocations and supporting
prices"*, J. Econ. Theory 129(1):192–224, 2006 — proved there in prose, and read off
the author-hosted PDF before we encoded anything (`docs/citations.md` records the
DOI). Our search found no machine-checked proof of either direction in Lean or in Isabelle;
the Coq side is recorded in that ledger as unverified (CoqEcon was unreachable), and the
searches themselves are recorded there rather than asserted.

Setting: a group of people with private information about what they value. A
*procedure* is any scheme for reaching a decision: somebody proposes something,
everybody checks whether they would accept it, and if everyone accepts, the
proposal stands. Nothing about the procedure is assumed to be efficient,
incentive-compatible, market-like, or well designed. Nobody has been told to talk
in prices. There is no market and no auctioneer in the model.

The theorem: such a procedure reliably reaches efficient outcomes **if and only
if** its messages can be read as carrying prices.

One direction is the classical fact that competitive prices deliver efficient
outcomes — the First Welfare Theorem. The other direction is the strange one, and
it is the result worth staring at. If your procedure works, then it is *already* a
price system, whether or not anyone intended it. You do not get to design a clever
non-price mechanism that achieves efficient allocation. The prices are neither
assumed nor chosen: they can be **extracted mechanically from the messages**, as
"the most any agent could have been paid to accept this message instead of the one
he announced". A procedure that reliably allocates well cannot help but be quoting
prices.

The easy half takes a few lines. The hard step is the one economists skip in prose:
showing that each agent's individual worst case can be assembled into one coherent
scenario, which needs a message's meaning to depend only on each agent's own
information and not on what the others happen to hold. In our encoding that fact is
structural rather than assumed — a message *is* a profile of one valuing per agent,
so the set of profiles sending it is a product of per-agent sets, and the per-agent
maximizers assemble for free. We read this as the job their Privacy Preservation
condition is doing. That last sentence is **our reading of their text, not a claim
about what they say**; the encoding choice is stated in the file header so you can
disagree with it.

We also proved the class of such procedures is not empty: a concrete
"declare-everything" mechanism satisfies the hypothesis, so this characterizes
something rather than nothing.

<details>
<summary><b>Exact statement and axioms (12 results)</b></summary>

File: [`Econ/Prices.lean`](Econ/Prices.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

Central result `prop1`, stated as the paper's Proposition 1 reads — an if and only
if, with its Existence clause carried as a visible hypothesis:

```lean
def Efficient (u : N → K → ℝ) (k : K) : Prop :=
  ∀ k' : K, ∑ i : N, u i k' ≤ ∑ i : N, u i k

def PriceEquilibrium (u : N → K → ℝ) (p : N → K → ℝ) (k : K) : Prop :=
  (∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k) ∧
    (∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k)

theorem firstWelfare_of_priceEquilibrium
    (u : N → K → ℝ) (p : N → K → ℝ) (k : K)
    (h1 : ∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k)
    (h2 : ∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k) :
    Efficient u k

structure Protocol (N K M V : Type) where
  /-- `Λᵢ(vᵢ)`: the messages agent `i` finds acceptable at his own type. -/
  accept : N → V → Set M
  /-- `h : M → K`, the allocation announced at each message. -/
  outcome : M → K

def profile (valuation : V → K → ℝ) (u : N → V) : N → K → ℝ :=
  fun i => valuation (u i)

def accepted {N K M V : Type} (P : Protocol N K M V) (u : N → V) : Set M :=
  { m | ∀ i : N, m ∈ P.accept i (u i) }

def hasExistence {N K M V : Type} (P : Protocol N K M V) : Prop :=
  ∀ u : N → V, (accepted P u).Nonempty

def realizesEfficient {N K M V : Type} [Fintype N] (P : Protocol N K M V)
    (valuation : V → K → ℝ) (u : N → V) : Prop :=
  ∀ m ∈ accepted P u, Efficient (profile valuation u) (P.outcome m)

def fibre {N K M V : Type} (P : Protocol N K M V) (i : N) (m : M) : Set V :=
  { v | m ∈ P.accept i v }

def netValue (valuation : V → K → ℝ) (v : V) (k khat : K) : ℝ :=
  valuation v k - valuation v khat

def netValueAt (valuation : V → K → ℝ) (k khat : K) : V → ℝ :=
  fun v => netValue valuation v k khat

noncomputable def messagePrices {N K M V : Type} (P : Protocol N K M V)
    (valuation : V → K → ℝ) (m : M) : N → K → ℝ :=
  fun i k => sSup (netValueAt valuation k (P.outcome m) '' fibre P i m)

variable {V : Type} [Fintype V]

theorem fibre_finite {N K M V : Type} [Fintype V] (P : Protocol N K M V) (i : N) (m : M) :
    (fibre P i m).Finite

theorem messagePrices_announced_eq_zero {N K M V : Type} [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M) (i : N) (v : V)
    (hv : v ∈ fibre P i m) :
    messagePrices P valuation m i (P.outcome m) = 0

theorem messagePrices_individual_optimal {N K M V : Type} [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M) (u : N → V)
    (hm : m ∈ accepted P u) (i : N) (k' : K) :
    valuation (u i) k' - messagePrices P valuation m i k' ≤
      valuation (u i) (P.outcome m) - messagePrices P valuation m i (P.outcome m)

theorem messagePrices_attained {N K M V : Type} [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M) (i : N) (k : K)
    (v : V) (hv : v ∈ fibre P i m) :
    ∃ w ∈ fibre P i m,
      messagePrices P valuation m i k = netValue valuation w k (P.outcome m)

theorem sum_messagePrices_le_zero {N K M V : Type} [Fintype N] [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (m : M)
    (hreal : ∀ (u : N → V), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (hv : ∀ i : N, ∃ v, v ∈ fibre P i m) (k : K) :
    ∑ i : N, messagePrices P valuation m i k ≤ 0

theorem prop1_onlyIf {N K M V : Type} [Fintype N] [Fintype V]
    (P : Protocol N K M V) (valuation : V → K → ℝ)
    (hreal : ∀ (u : N → V) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (u : N → V) (m : M) (hm : m ∈ accepted P u) :
    PriceEquilibrium (profile valuation u) (messagePrices P valuation m) (P.outcome m)

theorem prop1_if {N K M V : Type} [Fintype N]
    (P : Protocol N K M V) (valuation : V → K → ℝ) (p : M → N → K → ℝ)
    (h : ∀ (u : N → V) (m : M), m ∈ accepted P u →
        PriceEquilibrium (profile valuation u) (p m) (P.outcome m))
    (u : N → V) : realizesEfficient P valuation u

theorem prop1 {N K M V : Type} [Fintype N] [Fintype V] (P : Protocol N K M V)
    (valuation : V → K → ℝ) (hex : hasExistence P) :
    (∀ u : N → V, realizesEfficient P valuation u) ↔
      ∃ (p : M → N → K → ℝ), ∀ (u : N → V) (m : M), m ∈ accepted P u →
        PriceEquilibrium (profile valuation u) (p m) (P.outcome m)

noncomputable def efficientOutcome [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) (u : N → V) : K :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset K)
    (fun k => ∑ i : N, valuation (u i) k) Finset.univ_nonempty)

noncomputable def directRevelation [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) : Protocol N K (N → V) V where
  accept := fun i v => { m | m i = v }
  outcome := fun d => efficientOutcome valuation d

theorem directRevelation_hasExistence [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) :
    hasExistence (P

theorem directRevelation_realizes [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) (u : N → V) :
    realizesEfficient (directRevelation valuation) valuation u

theorem exists_prices_directRevelation [Fintype K] [Nonempty K]
    (valuation : V → K → ℝ) :
    ∃ (p : (N → V) → N → K → ℝ), ∀ (u : N → V) (m : N → V),
        m ∈ accepted (directRevelation valuation) u →
          PriceEquilibrium (profile valuation u) (p m)
            ((directRevelation valuation).outcome m)
```

Read it left to right: "the procedure announces an efficient allocation at every
message its users would accept" is *equivalent* to "there is a price vector attached
to each message such that, whenever a profile of types accepts that message, the
allocation it announces is a competitive equilibrium for those types at those
prices." `PriceEquilibrium` is Definition 2 verbatim: agent-wise optimality
`u i k' - p i k' ≤ u i k - p i k` for every agent and every alternative allocation,
plus the aggregate condition `∑ i, p i k' ≤ ∑ i, p i k`.

The two halves are proved separately and one is nearly free.
`firstWelfare_of_priceEquilibrium` (prices ⇒ efficiency, the First Welfare Theorem)
uses **no** efficiency hypothesis and no finiteness on the allocation set — it is
adding up inequalities. The content is `prop1_onlyIf`, via `messagePrices_attained`
and `sum_messagePrices_le_zero`: prices are defined as a supremum of each agent's
surplus over exactly the types who would have accepted the message he did, and the
per-agent maximizers are then assembled into a single profile.

Two honest scope notes, both also in the file header. Agents are modelled
homogeneous — one value type shared by all — which is why a per-agent refactor is a
logged prerequisite for the bit-counting branch. And `hex` is *carried because the
paper states the result for protocols where a message is always available, but our
proof never consumes it*; Lean even warns us so, and we left the warning in place
rather than deleting the hypothesis and quietly narrowing the theorem.

Non-vacuity is witnessed, not asserted: `directRevelation`,
`directRevelation_realizes` and `exists_prices_directRevelation` exhibit a
declare-everything protocol that satisfies the left side.

Axiom set of all twelve: `propext, Classical.choice, Quot.sound`.
</details>

## 4. Barter contains no money

Kiyotaki and Wright's 1989 model is the standard answer to "why would anybody
accept a thing nobody wants to consume?" Three goods, three kinds of people; each
kind consumes one good and can produce a different one, so nobody can eat what
they make. Trading is pairwise, random, and nobody is owed anything.

This first slice formalizes the rules of the game and the definition of a medium
of exchange ("when a commodity is accepted in trade not to be consumed or used in
production, but to be used to facilitate further trade, it becomes a medium of
exchange"), then proves the two facts that need no economics at all:

- If everybody accepts only goods they personally want to consume — pure barter —
  then **no** good is a medium of exchange. No payoffs, no meeting rates, no
  equilibrium concept involved. Money is not "inefficient barter"; it is
  structurally a different thing.
- Kiyotaki and Wright cap their own case analysis with a sentence in prose: there
  are "exactly eight ways" to make the three relevant comparisons. Here that
  count is *computed*, so their case analysis has eight cases rather than nine.

Two of these six results depend on **no axioms whatsoever**, which is as
constructive as mathematics gets.

Worth saying, because it cuts against how this literature is usually described: the
1989 model is a **commodity-money** model. Three perishable goods, no issuing
authority, no money supply variable. It is not a defence of fiat money and it is
not a refutation of it.

<details>
<summary><b>Exact statement and axioms (6 results)</b></summary>

File: [`Econ/Medium.lean`](Econ/Medium.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

`barter_is_not_a_medium (m : Good) : ¬ isMedium barter m` — immediate from the
definitions, and it uses **no axioms at all**: under the barter rule agent `i`
accepts a good only if it is the one he produces, so the medium condition
(`i` accepts `m`, and `m ≠ i`) is unsatisfiable.

`eight_ways` turns their prose cardinality into a computation. Their reduced
strategies are "each of three types picks one of the two goods it can hold", which
we encode as a dependent type:

```lean
abbrev Good := Fin 3

def prodA : Good → Good := fun i => i + 1

def prodB : Good → Good := fun i => i - 1

theorem models_are_distinct_and_nobody_is_self_sufficient :
    (∃ i, prodA i ≠ prodB i) ∧ (∀ m : Good, prodA m ≠ m ∧ prodB m ≠ m)

abbrev Tau : Type := Good → Good → Good → Bool

def trades (τ : Tau) (i h j k : Good) : Bool := (τ i j k) && (τ h k j)

theorem trades_symmetric (τ : Tau) (i h j k : Good) :
    trades τ i h j k = trades τ h i k j

def holdable (i : Good) : Finset Good := Finset.univ.erase i

abbrev ReducedProfile : Type := (i : Good) → { g : Good // g ∈ holdable i }

theorem card_holdable (i : Good) : Fintype.card (holdable i) = 2

theorem eight_ways : Fintype.card ReducedProfile = 8

def isMedium (τ : Tau) (m : Good) : Prop :=
  ∃ (i j : Good), m ≠ i ∧ τ i j m = true

def barter : Tau := fun i _j m => decide (m = i)

theorem barter_is_not_a_medium (m : Good) : ¬isMedium barter m

def modelAFundamental : Tau :=
  fun i _j m => decide (i = 1 ∧ m = 0)

theorem modelAFundamental_has_a_medium : isMedium modelAFundamental 0
```

So "exactly eight ways" is a `#eval`-able fact about a type rather than a sentence in
a paper — which is the least we can do before claiming to have reproduced their case
analysis. `trades_symmetric` also uses no axioms; `modelAFundamental_has_a_medium`
uses only `propext`, and the rest sit inside `propext, Classical.choice, Quot.sound`.
</details>

## 5. Cheap money buys a house that cannot be finished

Here is how Mises put it, in his own words: the whole entrepreneurial class is like "a
master-builder whose task it is to erect a building out of a limited supply of building
materials", who "overestimates the quantity of the available supply", "oversizes the
groundwork and the foundations", and "only discovers later in the progress of the
construction that he lacks the material needed for the completion of the structure". His
conclusion: "our master-builder's fault was not overinvestment, but an inappropriate
employment of the means at his disposal."

That is a simile, and a simile is not a proof. What we did with it was to build the
smallest model in which the simile's *mechanism* could literally happen, and check what
falls out. The model is deliberately tiny: one physical input (the stuff you consume while
building), one unit of it in the whole economy, and two blueprints. Blueprint **A** costs
one unit, finishes in one stage, pays one. Blueprint **B** costs one unit at each of two
stages — so it needs two units that do not exist — and pays three.

The result is a threshold. Below an interest factor of 2, B looks better than A; above it,
A looks better; at exactly 2 they tie, and that is the only rate at which they tie. Nothing
about the technology moves as the rate changes, and the economy's ability to *finish*
things is identical at every rate — what changes is only how much the future is discounted.
Over an entire interval of rates, not at one plotted point, the ranking picks the blueprint
the savings cannot complete.

**And then we tested our own result, and it cost us a claim.** An adversarial reviewer was
asked whether the threshold is doing economic work or just arithmetic, and the answer was
arithmetic: with *two* units of savings, where both blueprints are perfectly affordable,
the ranking still flips at exactly 2. So the flip by itself is a lemma about discounting
dated costs, and it is not a feasibility fact at all. We have made that a theorem of its
own rather than quietly keeping the stronger story: the step from "cheap money re-ranks the
menu" to "cheap money causes a boom" needs one more premise, that a builder is free to
*start* what the goods cannot pay for. The file now says what credit has to mean for that
premise to say anything, and admits that credit is a parameter we plug in, not something we
derive.

**A second honest finding, this one about Mises rather than about us.** Two paragraphs
before the simile, Mises describes the mistake more precisely than the simile does: a real
fund of capital goods exists, and "deluded by the cheap money", entrepreneurs "act as if" a
larger fund were available — "they outbid one another in competing for a share of a supply
of capital goods which is insufficient for the realization of their overambitious plans".
Notice where the impossibility sits in that sentence: in the *sum* of the plans, not in any
one of them. Each plan is sound taken alone. Our model has one builder and one fund, so it
can show a plan overreaching, but it cannot show the thing he is actually describing, which
is many sound plans that only fail added together. And in the paragraph immediately after
the simile he insists that at the turning point the relevant goods are
not scarce at all: "raw materials, primary commodities, half-finished manufactures and
foodstuffs are not lacking at the turning point... On the contrary, the crisis is precisely
characterized by the fact that these goods are offered in such quantities as to make their
prices drop sharply." Our bust consists of a physical shortage of the input good. As a
model of *the moment the boom breaks*, ours therefore predicts the opposite of what he says
happens. What survives is the *before-the-fact* claim — the plan called for more of a good
than the plan's resources allowed — which is a statement about a plan's arithmetic, not
about that good's price when the project fails. This file captures the
feasibility shadow of his idea, not the idea.

<details>
<summary><b>Exact statement and axioms (20 results)</b></summary>

File: [`Econ/Structure.lean`](Econ/Structure.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
noncomputable def pv1 (V c R : ℝ) : ℝ := V / R - c / R

noncomputable def pv2 (V c₁ c₂ R : ℝ) : ℝ := V / R ^ 2 - (c₁ / R + c₂ / R ^ 2)

noncomputable def pvA (R : ℝ) : ℝ := pv1 1 1 R

noncomputable def pvB (R : ℝ) : ℝ := pv2 3 1 1 R

theorem pv2_unit_cost (V R : ℝ) (hR : R ≠ 0) : pv2 V 1 1 R = (V - 1 - R) / R ^ 2

theorem A_feasible : (1 : ℝ) ≤ 1

theorem B_infeasible : ¬ ((1 : ℝ) + 1 ≤ 1)

theorem pvA_zero (R : ℝ) : pvA R = 0

theorem pvB_closed_form (R : ℝ) (hR : R ≠ 0) : pvB R = (2 - R) / R ^ 2

theorem select_infeasible_below (R : ℝ) (hR : (1 : ℝ) ≤ R) (hR2 : R < 2) :
    pvA R < pvB R

theorem crossing_unique (R : ℝ) (hR : (0 : ℝ) < R) : pvB R = pvA R ↔ R = 2

theorem ranking_flip_needs_no_shortfall :
    ((1 : ℝ) + 1 ≤ 2) ∧ ((1 : ℝ) ≤ 2) ∧
    (∀ R : ℝ, (1 : ℝ) ≤ R → R < 2 → pvA R < pvB R) ∧
    (∀ R : ℝ, (2 : ℝ) < R → pvB R < pvA R)

def sunkB : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | _ => 2

def residualAfterB : ℕ → ℝ := fun d => 1 - sunkB d

theorem starting_B_forecloses_A : residualAfterB 1 < 1

theorem residual_after_B_is_exhausted : residualAfterB 2 = -1

theorem feasible_menu_is_safe {P : Type} [Fintype P] (feasible : P → Prop)
    [inst : DecidablePred feasible] (obj : P → ℝ) (hnon : ∃ p, feasible p) :
    ∃ p, feasible p ∧ ∀ q, feasible q → obj p ≥ obj q

theorem sunk_monotone (costs : ℕ → ℝ) (hc : ∀ n, 0 ≤ costs n) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    (Finset.range d₁).sum costs ≤ (Finset.range d₂).sum costs

theorem pv_ranking_iff_below_threshold (R : ℝ) (hR : (0 : ℝ) < R) :
    pvA R < pvB R ↔ R < 2

theorem sunk_strict (costs : ℕ → ℝ) (hc : ∀ n, 0 ≤ costs n) {d₁ d₂ : ℕ} (h : d₁ < d₂)
    (hpos : ∃ n, d₁ ≤ n ∧ n < d₂ ∧ 0 < costs n) :
    (Finset.range d₁).sum costs < (Finset.range d₂).sum costs

theorem credit_enlarges_menu_iff_shortfall_exists (S L : ℝ) (hL : 0 < L) :
    (∃ c : ℝ, S < c ∧ c ≤ S + L) ∧ (∀ c : ℝ, c ≤ S → c ≤ S + L)

theorem no_credit_no_gap (S : ℝ) : ∀ c : ℝ, c ≤ S + 0 ↔ c ≤ S

noncomputable def pvBp : Blueprint → ℝ → ℝ
  | .A => pvA
  | .B => pvB

def goodsFeasibleBp : Blueprint → Prop
  | .A => (1 : ℝ) ≤ 1
  | .B => (2 : ℝ) ≤ 1

theorem A_goodsFeasible : goodsFeasibleBp .A

theorem B_not_goodsFeasible : ¬ goodsFeasibleBp .B

theorem unfinishable_wins_iff_below_threshold (R : ℝ) (hR : (0 : ℝ) < R) :
    (∃ p : Blueprint, ¬ goodsFeasibleBp p ∧
        ∀ q : Blueprint, q ≠ p → pvBp q R < pvBp p R) ↔ R < 2

theorem no_boom_above_threshold (R : ℝ) (hR : (0 : ℝ) < R) (h : (2 : ℝ) ≤ R) :
    ¬ ∃ p : Blueprint, ¬ goodsFeasibleBp p ∧
        ∀ q : Blueprint, q ≠ p → pvBp q R < pvBp p R
```

`pvA` and `pvB` are present values of the two blueprints under dated costs, in the same
dated-input style as the reswitching file. The supporting lemma `pvB_closed_form` proves
`pvB R = (2 - R) / R²` — the curve the pre-Lean search found numerically over thousands
of rational-rate comparisons, proved once here instead of sampled. `pvA_zero` says
`pvA R = 0` for *every* rate: cost and payoff land in the same stage, so the affordable
process is invisible to the interest rate, which is precisely why distorting the rate can
re-rank the menu without changing what is affordable.

`ranking_flip_needs_no_shortfall` is the self-correction, stated as a theorem: the first two
conjuncts say that at two units of savings both blueprints are affordable, and the third
says the ranking still flips. `starting_B_forecloses_A` is where the cost of continuing
actually lives — after two stages of the long blueprint there is not zero of the input
left, there is *negative* one, which is not a physical quantity but a record of how far the
plan outran the goods. `sunk_monotone` is kept as a foil: monotonicity of a sum of
nonnegative terms is true of the identically zero sequence, so it is not about anybody's
decision, and `sunk_strict` adds the one hypothesis that makes it say something.

Every declaration in this file rests on the same three axioms: `propext, Classical.choice,
Quot.sound`. That is mathlib's usual fare and contains no economic assumption; the audit
rows are in `docs/ledger.md`.

What this file is **not**: not a price model, not an equilibrium model, not a theory of
how the interest rate gets set (the rate is an input here, not an outcome), and — for the
reasons given above, quoted from the primary text — not a formalization of Mises's own
business-cycle claim. One homogeneous input good; the payoff `V` is exogenous data, and it
is doing real work in the witness, since B is attractive because it pays 3.
`docs/ledger.md` records that an earlier constant-payoff version of "the boom destroys
value" was automatically true and therefore worthless, which is the reason the rate channel
is load-bearing.

Four declarations were added when adversarial reviewers attacked this file, and one of them
replaces a claim we had been making too strongly:

```lean
theorem A_goodsFeasible : goodsFeasibleBp .A
theorem B_not_goodsFeasible : ¬ goodsFeasibleBp .B

theorem unfinishable_wins_iff_below_threshold (R : ℝ) (hR : (0 : ℝ) < R) :
    (∃ p : Blueprint, ¬ goodsFeasibleBp p ∧
        ∀ q : Blueprint, q ≠ p → pvBp q R < pvBp p R) ↔ R < 2

theorem no_boom_above_threshold (R : ℝ) (hR : (0 : ℝ) < R) (h : (2 : ℝ) ≤ R) :
    ¬ ∃ p : Blueprint, ¬ goodsFeasibleBp p ∧
        ∀ q : Blueprint, q ≠ p → pvBp q R < pvBp p R
```

The equivalence is the one to read. The plan that cannot be finished is the strict winner over
the whole menu *exactly* below the threshold: a low rate is enough to produce that choice, and
nothing at or above the threshold produces it. The earlier version of this claim
(`feasible_menu_is_safe`) turned out to be a tautology about maxima. It is still in the file,
labelled as housekeeping, because deleting our own overstatement would hide the lesson.

</details>

## 6. The demand curve has to slope down, until it is allowed to

Here is a claim one of the twentieth century's most combative economists made about his
own method. Rothbard wrote that as the price falls, "the quantity demanded must always
either remain the same or increase, never decrease", and he took this to be a theorem
about action itself: not a statistical regularity, not a modelling assumption, something
no possible exception could survive. Then, a few pages later, he noticed that the argument
was thinner once a buyer could purchase more than one unit, and called in the law of
marginal utility to "reinforce the aforementioned rule".

We proved the first half and broke the second, and the split is the interesting part.

**If you can buy at most one thing, the law is a theorem, and it is cheaper than anyone
claimed.** It needs one assumption — having more money left over is better — plus the
ordinary idea that the buyer chose the best thing available. It needs nothing at all about
how the buyer ranks the good: no value scale, no diminishing marginal utility, no
continuity, nothing about preferences. The reason is purely geometric. At the low price,
"buy it and keep the change" was affordable. At the high price, "don't buy it and keep
everything" is affordable. Both comparisons are always on the table, so a buyer who buys
only when things are expensive has ranked three options in a circle. That is the whole
proof.

**If a buyer may buy two things, the law is not a theorem of choice alone.** The counterexample
is fully written out, not hand-waved: income 6, prices 2 and 3, a ranking in which every row
strictly prefers more money left over, checked line by line by the machine. At price 2 the buyer
takes one unit; at price 3 the same buyer takes two. Demand rose with price in a world where
nothing about "more is better" was violated (`two_unit_law_is_false`, over the whole budget set —
including a three-unit bundle a first version of this file had quietly left out).

**But it is a theorem of choice plus the value scale, and the value scale is exactly what
Rothbard assumed.** We had this backwards in an earlier draft, said the premise he reached for
was not the one that closes the gap, and were wrong. Stated properly — a buyer with a maximum
buying price for each successive unit, which is what "position on his value scale" means — such a
buyer's demand cannot rise with price, and no diminishing-marginal-utility assumption is even
needed to see it (`ladder_never_rises`). More sharply, our own Giffen buyer is **not** a
value-scale buyer at all: no ladder reproduces it, because at price 2 it must rate the second unit
below 2 and at price 3 above 3 (`this_buyer_has_no_ladder`). So the honest finding is not that
Rothbard's premise fails. It is that his premise is **load-bearing** — remove it and the reversal
appears — which is a weaker claim and a true one.

We also had the scope of his sentence wrong. The p. 120 line is about the **market** curve, with
low-valuation buyers "dropping out", made under a one-unit restriction he states out loud two
pages later. Our one-unit theorem is about a **single** buyer, which is stronger: his market
curve is the sum of individual curves, the step he himself prescribes. At this stage we prove more
than he did, from less than he assumed. And what he called a reinforcement turns out to be the
whole weight of the many-unit case — which is the correction a proof assistant is good for: not
refuting famous economists, but finding the exact hinge a claim turns on, even when the hinge was
in the author's favour and our first draft mis-said it.

<details>
<summary><b>Exact statement and axioms (23 results)</b></summary>

File: [`Econ/Demand.lean`](Econ/Demand.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
structure Pref where
  rank : ℕ → ℕ → ℕ
  money_mono : ∀ q m m', m < m' → rank q m < rank q m'

theorem one_unit_law_of_demand (P : Pref) (M p p' : ℕ) (_hp : 1 ≤ p) (hpp : p < p')
    (hbuy : p' ≤ M)
    (hlow : optimum P p M 0 M)
    (hhigh : optimum P p' M 1 (M - p')) : False
```

Preferences are rankings into `ℕ`, so completeness and transitivity come for free — this
is the ordinal case, where only the order of ranks means anything, exactly as Mises and
Rothbard insisted. `money_mono` is the only behavioural assumption. The theorem is a
`False` conclusion: the two choices cannot both be optimal.

The three declarations that carry the argument:

```lean
def affordable (p M q m : ℕ) : Prop := q * p + m ≤ M

structure Pref where
  rank : ℕ → ℕ → ℕ
  money_mono : ∀ q m m', m < m' → rank q m < rank q m'

def optimum (P : Pref) (p M q m : ℕ) : Prop :=
  affordable p M q m ∧
    ∀ q' m', affordable p M q' m' → P.rank q' m' ≤ P.rank q m

theorem one_unit_law_of_demand (P : Pref) (M p p' : ℕ) (_hp : 1 ≤ p) (hpp : p < p')
    (hbuy : p' ≤ M)
    (hlow : optimum P p M 0 M)
    (hhigh : optimum P p' M 1 (M - p')) : False

theorem one_unit_law_of_demand'_exists (P : Pref) (M p p' : ℕ) (hp : 1 ≤ p) (hpp : p < p')
    (hbuy : p' ≤ M)
    (hlow : ∃ m, optimum P p M 0 m)
    (hhigh : ∃ m, optimum P p' M 1 m) : False

def giffenRank (q : Fin 3) (m : Fin 7) : ℕ :=
  if q.val = 0 then
    if m.val = 6 then 30 else m.val
  else if q.val = 1 then
    if m.val ≤ 2 then m.val
    else if m.val = 3 then 10
    else if m.val = 4 then 50
    else 51 + (m.val - 4)
  else if m.val ≤ 1 then 40 + m.val else 45 + (m.val - 2)

theorem giffen_monotone : ∀ q : Fin 3, ∀ m₁ m₂ : Fin 7,
    m₁.val < m₂.val → giffenRank q m₁ < giffenRank q m₂

theorem giffen_demand_rises :
    (∀ q : Fin 3, ∀ m : Fin 7, q.val * 2 + m.val ≤ 6 → giffenRank q m ≤ giffenRank 1 4) ∧
    (∀ q : Fin 3, ∀ m : Fin 7, q.val * 3 + m.val ≤ 6 → giffenRank q m ≤ giffenRank 2 0)

theorem giffen_reversal_is_strict :
    giffenRank 1 4 > giffenRank 2 2 ∧ giffenRank 1 4 > giffenRank 0 6 ∧
    giffenRank 2 0 > giffenRank 1 3 ∧ giffenRank 2 0 > giffenRank 0 6

theorem giffen_feasible : 1 * 2 + 4 ≤ 6 ∧ 2 * 3 + 0 ≤ 6

theorem giffen_cycle_leg_missing : 2 * 2 + 2 ≤ 6 ∧ ¬(1 * 3 + 4 ≤ 6)

def r0 : ℕ → ℕ := fun m => if m = 6 then 30 else if m < 6 then m else m + 24

def r1 : ℕ → ℕ :=
  fun m => if m ≤ 2 then m else if m = 3 then 10 else if m = 4 then 50 else 51 + (m - 4)

def r2 : ℕ → ℕ := fun m => if m ≤ 1 then 40 + m else 45 + (m - 2)

def grank (q m : ℕ) : ℕ :=
  if q = 0 then r0 m else if q = 1 then r1 m else if q = 2 then r2 m else m

theorem r0_lt (m) (h : m < 6) : r0 m = m

theorem r0_6 : r0 6 = 30

theorem r0_gt (m) (h : 6 < m) : r0 m = m + 24

theorem r1_le (m) (h : m ≤ 2) : r1 m = m

theorem r1_3 : r1 3 = 10

theorem r1_4 : r1 4 = 50

theorem r1_gt (m) (h : 4 < m) : r1 m = 51 + (m - 4)

theorem r2_le (m) (h : m ≤ 1) : r2 m = 40 + m

theorem r2_gt (m) (h : 1 < m) : r2 m = 45 + (m - 2)

theorem extends_giffenRank :
    ∀ q : Fin 3, ∀ m : Fin 7, grank q.val m.val = giffenRank q m

theorem grank_mono : ∀ q m m', m < m' → grank q m < grank q m'

def Pg : Pref := ⟨grank, grank_mono⟩

theorem giffen_optimum_price2 : optimum Pg 2 6 1 4

theorem giffen_optimum_price3 : optimum Pg 3 6 2 0

theorem two_unit_law_is_false :
    optimum Pg 2 6 1 4 ∧ optimum Pg 3 6 2 0 ∧ 2 < 3 ∧ 1 < 2

def surplus (V : ℕ → ℤ) (p : ℤ) (q : ℕ) : ℤ := (Finset.range q).sum V - (q : ℤ) * p

def bestBuy (V : ℕ → ℤ) (p : ℤ) (q : ℕ) : Prop :=
  ∀ q' : ℕ, surplus V p q' ≤ surplus V p q

theorem ladder_never_rises (V : ℕ → ℤ) {p p' : ℤ} (hpp : p < p') {q q' : ℕ}
    (hq : bestBuy V p q) (hq' : bestBuy V p' q') : q' ≤ q

def RepresentedBy (P : Pref) (V : ℕ → ℤ) : Prop :=
  ∀ q m q' m', P.rank q m < P.rank q' m' ↔
    (Finset.range q).sum V + (m : ℤ) < (Finset.range q').sum V + (m' : ℤ)

theorem this_buyer_has_no_ladder (V : ℕ → ℤ) (hV : RepresentedBy Pg V) : False
```

`two_unit_law_is_false` is the counterexample checked over the full budget set (all
quantities, not a truncated grid). `ladder_never_rises` is the many-unit law *with* the
value scale: a buyer with a maximum buying price per unit never demands more as price
rises, and no monotonicity of the ladder is assumed. `this_buyer_has_no_ladder` closes it —
our Giffen buyer is not representable by any such ladder, so it is a counterexample to the
law *without* the value scale, not to Rothbard's argument, which assumes one.

Axiom accounting, all 23 declarations, read from the compiler and not from memory.
`propext, Quot.sound`: the two one-unit theorems, `two_unit_law_is_false`,
`giffen_optimum_price2`, `giffen_optimum_price3`, `grank_mono`, and four of the nine
row lemmas. `propext, Classical.choice, Quot.sound`: `ladder_never_rises` and
`this_buyer_has_no_ladder` (the choice is `by_contra`, as both are negative statements).
`propext`: `giffen_demand_rises`, `giffen_reversal_is_strict`. **No axioms at all**:
`giffen_monotone`, `giffen_feasible`, `giffen_cycle_leg_missing`, `extends_giffenRank`,
and five of the nine row lemmas. The `Pref` structure has no
cardinal-utility field and no `StrictConvexOn` hypothesis, so nothing here can be
dismissed as an artifact of smoothness.

Two honest limits. There are only two dimensions — the good and a composite numeraire —
so income and substitution effects are not separable and nothing here is a statement about
the Slutsky equation. "Giffen" is used here only in the weak sense of an upward-sloping
quantity-price pair; inferiority in the numeraire is an income-effect claim and no
declaration here examines behaviour across incomes. We are not claiming demand curves
usually slope up.
</details>

## 7. Many sound plans that fail only when added together

Mises's own account of the boom is not really about a single bad project. It is about a
number of projects, each of which looks fine, that cannot all be finished. In his words, the
entrepreneurs have a real fund of capital goods, and "deluded by the cheap money, they act
as if" a bigger fund were available, so "they outbid one another in competing for a share of
a supply of capital goods which is insufficient for the realization of their overambitious
plans."

There is a piece of mathematics in that sentence, and it is worth separating from the rest,
because the rest is not mathematics. It is the claim that **the impossibility can belong to
the list and to no member of it.** That much is provable, and cheaply, and we have done it
so that everyone knows exactly how much of the boom story is arithmetic.

Three plans, one fund. Each plan uses strictly less than the whole fund — indeed the fund
covers any single plan more than over — and yet the three together overflow it. Add a fourth
condition and the result gets sharper: you can pick the plans so that *removing any one of
them* leaves the other two comfortably inside the fund. So there is no culprit to find. A
planner auditing a single plan, even checking it honestly against the whole fund, finds
nothing wrong with it.

Then the version with credit, which is the minimum this file will let "credit" mean. The
real fund is `F`; a credit line makes the planners reckon with `F + L`. The plans can be
chosen so that every one of them is affordable under the *real* fund, every one satisfies
the inflated figure they are actually acting on, and the plans together still exceed the real
fund. Notice what that leaves out: nobody's plan is too big, nobody violates the constraint
they think they face, and the shortfall appears nowhere in any individual plan. Credit, in
this file, is a fact about sums rather than a fact about prices.

The last theorem is the one with the most human shape. A set of plans can be jointly
feasible, and then one more plan — individually affordable, strictly smaller than the whole
fund, sound judged by itself — makes the whole set infeasible. Nothing about the earlier
plans had to change. That is what an expansion in which each new project looks fine actually
is.

What this file pointedly does **not** say: that anyone is deceived, that anyone is at fault,
that the extra plans came from credit, or that the interest rate is what shrinks plans. The
last question is the important one, and it is answerable here only in a weakened form. A
per-plan cap protects the aggregate only if it caps each plan at a *share* of the fund, and
that share depends on how many planners there are — a number no single planner knows. Whether
a change in the interest rate moves plans from the safe sense to the unsafe sense is a
question about how much borrowing people want at each rate, and this file contains no such
function, so it does not answer it. We would rather hand you the boundary than a story.

<details>
<summary><b>Exact statement and axioms (6 results)</b></summary>

File: [`Econ/Aggregate.lean`](Econ/Aggregate.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
theorem individually_undersized_sum_exceeds (F : ℝ) (hF : (0 : ℝ) < F) :
    ∃ p : Fin 3 → ℝ, (∀ i, 0 < p i ∧ p i < F) ∧ F < p 0 + p 1 + p 2

theorem fair_division_is_feasible {n : ℕ} (hn : 0 < n) (F : ℝ) (hF : (0 : ℝ) ≤ F)
    (p : Fin n → ℝ) (hp : ∀ i, p i ≤ F / n) : Finset.univ.sum p ≤ F

theorem per_plan_cap_at_the_whole_fund_is_not_enough (F : ℝ) (hF : (0 : ℝ) < F) :
    (∃ p : Fin 2 → ℝ, (∀ i, 0 ≤ p i ∧ p i ≤ F) ∧ F < p 0 + p 1) ∧
    (∀ p : Fin 2 → ℝ, (∀ i, p i ≤ F / 2) → p 0 + p 1 ≤ F)

theorem delusion_needs_no_oversized_plan (F L : ℝ) (hF : (0 : ℝ) < F) (hL : (0 : ℝ) < L) :
    ∃ p : Fin 2 → ℝ, (∀ i, 0 < p i ∧ p i ≤ F) ∧ (∀ i, p i ≤ F + L) ∧
      F < p 0 + p 1

theorem one_more_sound_plan_can_break_the_fund (F : ℝ) (hF : (0 : ℝ) < F) :
    ∃ p : Fin 2 → ℝ, ∃ q : ℝ, (∀ i, 0 < p i ∧ p i ≤ F) ∧ 0 < q ∧ q < F ∧
      p 0 + p 1 ≤ F ∧ F < p 0 + p 1 + q

theorem removing_any_single_plan_repairs_it (F : ℝ) (hF : (0 : ℝ) < F) :
    ∃ p : Fin 3 → ℝ, (∀ i, 0 < p i ∧ p i ≤ F) ∧ F < p 0 + p 1 + p 2 ∧
      p 0 + p 1 ≤ F ∧ p 0 + p 2 ≤ F ∧ p 1 + p 2 ≤ F
```

The witnesses are small on purpose: `3F/4` per plan for the overreaching list and for the
credit case, `2F/5` per plan for the blameless list, and two plans of `F/3` joined by one of
`F/2` for the marginal case.
`fair_division_is_feasible` is the one positive result — a `1/n` share cap works — and it is
stated for a general number of planners because the `n` is the point: the cap that protects
the aggregate is written in terms of a quantity no individual planner observes.
`per_plan_cap_at_the_whole_fund_is_not_enough` puts the failed rule and the working rule in
a single conjunction so the contrast cannot be lost.

These are arithmetic facts about sums, and the file says so in its own header; they are not a
theory of the boom, and none of them contains a price, a money stock, a bank, or an agent who
believes anything. `delusion_needs_no_oversized_plan` uses the enlarged perceived fund `F + L`
only as a bound the plans comfortably satisfy.

Axiom set of all six: `propext, Classical.choice, Quot.sound`.
</details>

## 8. The same amount of money, spent in the wrong order

A builder and a remodeler spend exactly the same amount in total. One is executable against the
dated deliveries; the other wants all of its outlay *before* they arrive, so it stalls — not because
the total is too big (it is the same number) but because it asked at the wrong time. Nothing
about the *amount* separates them.

This is what Mises's sentence evokes — "our master-builder's fault was not overinvestment, but
an inappropriate employment of the means at his disposal" — and section 5's own model could not
even evoke it. Section 5 tests a plan against one pile of savings with one sum: add up the
costs, compare to the pile. In that model two plans with the same total always share a fate,
necessarily. That is the collapse a mere budget constraint imposes, and it was a reviewer, not
us, who pointed it out.

**But we checked whether this is Mises's actual mechanism, and it is not.** An adversarial
reading (`deleg_f51b43f8`) found that Mises's builder fails by *overestimating the quantity of
the available supply* — his plan's total is bigger than the pile, and his materials are a stock
on hand with no arrival schedule. That is a **lump** failure: too big for the pile. The failure
in this file is the opposite: the total *fits* and only the timing is wrong. A dated/timing
violation is **our** mechanism, chosen because the "wrong lines, not too much" sentence invites
it — it is not the way Mises's own builder goes wrong. The `Econ/Shape.lean` header now says so
in a "where this model is NOT Mises's mechanism" section, and what this file really establishes
is a plain mathematical fact that needs no economist: executability against a dated supply is not
a function of total outlay.

The fix was to give the pile a calendar. Materials arrive in deliveries, and a plan is
executable only if it never asks for more than has arrived by that point. Once the test is
checking each stage rather than only the total, the two ideas come apart, and we proved both halves:

- A dated test is a real tightening: a plan that fits the deliveries fits the total, and the
  converse fails. A plan can fit the total and still be unexecutable.
- Two plans with **identical totals**, one executable against the dated supply and one not.
- The negative result we needed in order to be honest about section 5: any feasibility test
  that is a *function of the total alone* cannot tell two equal totals apart — the same input
  number, the same verdict. An earlier draft said this only for "the total" test; it is now a
  theorem in its own right (`total_only_blind`), with `lump_cannot_see_shape` as its instance.

Two stages is enough to force *quantity* and *shape* apart. We do not claim to have shown
that more stages could not bring in further effects — that is a modelling choice, not a theorem.

What this section still does not claim: nothing here says why anybody chose the unexecutable
plan. There is no credit, no interest rate, no actor and no belief in the file. It is about the
difference between a quantity and a shape, and it stops there.

<details>
<summary><b>Exact statement and axioms (6 results)</b></summary>

File: [`Econ/Shape.lean`](Econ/Shape.lean). A plan is two numbers (`out1`, `out2`); a supply is two numbers (`sup1`, `supTotal`).

Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
structure Plan where
  out1 : ℝ
  out2 : ℝ

structure Supply where
  sup1 : ℝ
  supTotal : ℝ

def lumpOK (a : Plan) (S : ℝ) : Prop := a.out1 + a.out2 ≤ S

def stageOK (a : Plan) (s : Supply) : Prop :=
  a.out1 ≤ s.sup1 ∧ a.out1 + a.out2 ≤ s.supTotal

theorem prefix_implies_lump {a : Plan} {s : Supply} (h : stageOK a s) : lumpOK a s.supTotal

theorem lump_does_not_imply_prefix :
    ∃ (a : Plan) (s : Supply), lumpOK a s.supTotal ∧ ¬ stageOK a s

theorem shape_matters :
    ∃ (a b : Plan) (s : Supply), a.out1 + a.out2 = b.out1 + b.out2 ∧
      stageOK a s ∧ ¬ stageOK b s

theorem lump_cannot_see_shape {a b : Plan} (hsum : a.out1 + a.out2 = b.out1 + b.out2) (S : ℝ) :
    lumpOK a S ↔ lumpOK b S

theorem total_only_blind (feasibility : ℝ → Prop) {a b : Plan}
    (hsum : a.out1 + a.out2 = b.out1 + b.out2) :
    feasibility (a.out1 + a.out2) ↔ feasibility (b.out1 + b.out2)

theorem dated_test_can_see_shape :
    ∃ (a b : Plan) (s : Supply), a.out1 + a.out2 = b.out1 + b.out2 ∧
      (stageOK a s ↔ ¬ stageOK b s)
```

The witnesses are `⟨1, 0⟩` (wants everything now) against the supply `⟨0, 1⟩` (nothing now, one
in total), and the equal-total pair is `⟨0, 1⟩` against `⟨1, 0⟩`, both totalling 1. Outlays and
supplies are unrestricted reals rather than nonnegative ones because none of the six results
needs the restriction, and a hypothesis that is never used is its own small dishonesty.

Axiom set of all six: `propext, Classical.choice, Quot.sound`.
</details>

## 9. Hayek's fall-off test, and the buffer that breaks it

Hayek's picture of a boom is a construction site. The economy has started a long structure, and
each period it must keep paying to finish what is already under way. If saving falls too fast,
the structure cannot be completed and some of the early stages are abandoned. He even names a
threshold, in the 1935 text: "a maximum rate at which the rate of saving may fall off", with the
trouble arriving "only when the decrease in saving is faster than this rate".

We went to read that sentence rather than argue about it. It is there, and it is careful:
"only when" makes a fast fall-off a **necessary** condition for failure, not a formula. Our own
notes had promised more than Hayek wrote — we had pencilled in "crisp iff-threshold over a
finite completion schedule", which was our inflation, not his claim. So we built a deliberately
small pipeline that can run his test: one process winding down, with bills of 10, 6 and 2 falling
due over three periods, and a fund that starts at some level and falls by the same amount each
period.

The answer is a split verdict, and it is the most interesting thing in this file.

- **At a tight budget, the one-period statistic happens to be right.** If the fund just barely
  covers the first bill (`S₀ = 10`), the maximum sustainable fall-off is 4 per period — exactly the
  rate at which the pipeline's need is falling, 10 to 6 (`tight_sustainable_is_instantaneous_decay`).
  That is one budget, on this schedule; we are not claiming the one-period test reads the true
  maximum in general — the very next bullet is the schedule where it does not.
- **Give the economy slack and the same test misfires.** Start the fund at 12 instead of 10 and
  the maximum sustainable fall-off rises to 5, which is *above* the rate at which the need is
  falling. So a fall-off of 5 — faster than the rate at which the need is falling (10 to 6) —
  finishes the whole structure: 12 covers 10, 7 covers 6, 2 covers 2. What this breaks is Hayek's
  *identification*, that the largest safe fall-off *is* the rate at which the completion-need
  falls (4): here the true maximum is 5, so outrunning that rate is safe. It does **not** refute
  his literal "only when" sentence — that falling too fast is *necessary* for failure — which this
  file neither asserts nor denies.
- **And the same reading misses a real failure.** Change the wind-down to bills 10, 6, **3** and
  start the fund at 10 falling at 3.9. The need still looks like it is falling at 4, so 3.9 is "not
  faster than this rate" and the test sees no danger — yet at period 2 only 2.2 is left for a bill
  of 3, and the structure fails. The instantaneous reading is wrong *both* ways: too strict when
  there is slack, too lax here. It is right only if "this rate" means the true maximum (3.5), which
  is not something a banker reads off "at any moment" (`instantaneous_reading_misses_a_failure`).
- **Why it flips — now a theorem, with its limit.** `covers_iff` states the general fact the
  whole example runs on: the fund covers the pipeline **exactly when** the budget reaches the first
  bill and the fall-off is at most `min (S₀-6) ((S₀-2)/2)`. Above the tight budget that ceiling
  rises with the budget, so slack genuinely raises the sustainable maximum; that ceiling formula is
  proved for *every* budget, and below `S₀ = 10` the feasible set is empty (the first bill cannot be
  paid, so there is no maximum at all). What is **not** general is the claim that the governing
  constraint "switches" exactly at `S₀ = 10`: the two arms tie there only because 10, 6, 2 is an
  arithmetic progression, and a different schedule crosses elsewhere — a feature of this example.
- **And sometimes the phrase has no content.** Add one process *starting* at period 1 and the
  pipeline's total need goes from 10 to 11 — it rises. "The rate at which the need for capital
  decreases" is then negative, so every positive fall-off counts as "faster" than it and the test
  discriminates nothing.

Two limits stated where they belong. That "the pipeline completes if the fund covers every bill
when it falls due" is *how feasibility is defined here*, not a result — the step from "the bill
is covered" to "the process is completed" is a modelling assumption, and dressing a definition in
an iff is the move we keep having to cut out of our own work. And the buffer result depends on a
choice we are naming rather than hiding: after the structure is finished there is nothing left to
fund. If instead the fund had to stay nonnegative after completion, the buffer example would
change — and we are *not* claiming that fixes Hayek up. We did not formalize that counterfactual,
and an off-file check by a reviewer found it is no clean rescue: forcing nonnegativity through the
next period makes the test too strict at the tight budget, and forcing it forever drives the
sustainable maximum to zero at every budget. The fork changes *which* budgets misfire, not whether
the one-period statistic ever misfires. Whether slack buys time depends on whether "interfering
with the processes already started" is about those processes, which is what the sentence says.

<details>
<summary><b>Exact statement and axioms (12 results)</b></summary>

File: [`Econ/Pipeline.lean`](Econ/Pipeline.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
def needA : ℕ → ℝ
  | 0 => 10
  | 1 => 6
  | 2 => 2
  | _ => 0

def needB : ℕ → ℝ
  | 1 => 5
  | 2 => 2
  | _ => 0

def fund (S₀ d : ℝ) (t : ℕ) : ℝ := S₀ - d * t

def covers (S₀ d : ℝ) : Prop :=
  needA 0 ≤ S₀ ∧ needA 1 ≤ S₀ - d ∧ needA 2 ≤ S₀ - 2 * d

noncomputable def dmax (S₀ : ℝ) : ℝ := min (S₀ - 6) ((S₀ - 2) / 2)

theorem falloff_faster_than_need_decay_covers :
    needA 0 - needA 1 < (5 : ℝ) ∧ covers 12 5

theorem buffered_sustainable_exceeds_instantaneous_decay :
    needA 0 - needA 1 < dmax 12

theorem tight_sustainable_is_instantaneous_decay :
    dmax 10 = needA 0 - needA 1

theorem feasible_at_sustainable (S₀ : ℝ) (hle : (10 : ℝ) ≤ S₀) : covers S₀ (dmax S₀)

theorem not_feasible_above_sustainable (S₀ d : ℝ)
    (hd : dmax S₀ < d) : ¬ covers S₀ d

theorem covers_iff (S₀ d : ℝ) : covers S₀ d ↔ ((10 : ℝ) ≤ S₀ ∧ d ≤ dmax S₀)

theorem downward_closed (S₀ d : ℝ) (hle : (10 : ℝ) ≤ S₀) (hd : d ≤ dmax S₀) :
    covers S₀ d

theorem dmax_at_two_budgets :
    dmax 10 = (10 : ℝ) - 6 ∧ dmax 12 = ((12 : ℝ) - 2) / 2

theorem aggregate_need_rises_when_a_process_starts :
    needA 0 + needB 0 = (10 : ℝ) ∧ needA 1 + needB 1 = 11

theorem need_decay_can_be_negative :
    (needA 0 + needB 0) - (needA 1 + needB 1) < (0 : ℝ)

def needC : ℕ → ℝ
  | 0 => 10
  | 1 => 6
  | 2 => 3
  | _ => 0

def coversC (S₀ d : ℝ) : Prop :=
  needC 0 ≤ S₀ ∧ needC 1 ≤ S₀ - d ∧ needC 2 ≤ S₀ - 2 * d

theorem instantaneous_reading_misses_a_failure :
    ((3.9 : ℝ) ≤ needC 0 - needC 1) ∧ ¬ coversC 10 3.9

theorem nothing_is_due_after_completion : needA 3 = (0 : ℝ)
```

`covers_iff` is the compact statement of everything the pair below it splits apart: the feasible
fall-offs at a budget are exactly the numbers at or below `dmax`, once the budget clears the first
bill. The middle two results are what make `dmax` a maximum rather than a guess: the sustainable rate
is attainable, and everything above it uncovers a date. `nothing_is_due_after_completion` is a
definitional unfolding, kept because the modelling fork above is a choice *about* that value; no
theorem in the file depends on it. No interest
rate, no price, no bank and no agent appears anywhere in the file.

Axiom set of all twelve: `propext, Classical.choice, Quot.sound`.
</details>

## 10. One fund, several processes: what a structure is, and what the sum hides

Hayek's word for what a boom distorts is a *structure*: many processes sitting at different stages,
each needing to be kept going while the oldest ones are finished. Section 9 ran its two
counterexamples on a single schedule of bills, and the fair objection is that one schedule is not a
structure at all. This section answers that objection, and turns up a fact worth having on its own.

A process is a list of bills falling due at successive dates. An economy is several of them running
at once, and what the fund has to meet on any given date is their **sum**.

- **Both of section 9's counterexamples survive being made of ordinary processes.** The bill pattern
  that let a "too fast" fall-off finish safely (10, then 6, then 2) is the sum of three winding-down
  processes: one paying 6, 4, 1; one paying 3, 1; one paying 1, 1, 1. And the pattern where a
  "slow enough" fall-off still ran out (10, 6, 3) is likewise the sum of three processes — none of
  which is starting anything, which is what makes that one hard to wave away. So neither result
  needed us to invent a single process that spends 10, then 6, then 2. No process behaves like that.
- **The fund cannot see who it owes.** A completely different trio (4, 4, 2 and 4, 1 and 2, 1)
  produces exactly the same bills on every date. Feasibility is a statement about sums, so to the
  fund the two economies are the same economy. And they really are different economies, not one
  economy relabelled: the first trio's opening bills are 6, 3 and 1, the second's are 4, 4 and 2,
  and squaring each before adding — a calculation no reordering changes — gives 46 against 36.
- **Only something starting can make the total need rise.** If every process asks for no more next
  date than it asks this date, the total cannot rise either — and the same holds from any date to
  the next, not just from the first to the second. So on the occasions when the total
  *does* rise — the case section 9's last bullet turned on, where Hayek's "rate at which the need
  for capital decreases" has gone negative and the phrase for it stops denoting — some process must
  be growing. That growth is our arithmetic on our own schedules. Hayek's sentence, "part of the
  fund available will be used to start new processes," is how he means the fund to be divided;
  nothing here proves that division necessary, and `docs/citations.md` C19 already says the
  structural theorem must not be cited as his.

One limitation we can now state instead of inheriting: our feasibility test only looks at the
first three dates, because that is the horizon section 9's test uses. An economy that asks for
nothing on those three dates and 100 on the fourth passes our test against a fund that would owe
100 against 7. The file says this about itself, as a proved fact, rather than leaving it to a
comment: `window_misses_a_late_bill`.

What this section is not: nobody here chooses anything, no price or interest rate appears, and
nothing starts a process by itself. The last result is a fact about sums of schedules, and "has
started" means only "demanding more next date than this one." The numerals are ours, not Hayek's.

<details>
<summary><b>Exact statement and axioms (14 results)</b></summary>

File: [`Econ/Processes.lean`](Econ/Processes.lean). Each schedule is written as an `if`-chain on the date so that its value at an arbitrary later date reduces; only the bills matter.

Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
abbrev Process := ℕ → ℝ

def aggregate (procs : List Process) (t : ℕ) : ℝ :=
  (procs.map (fun p => p t)).sum

def feasible (procs : List Process) (S₀ d : ℝ) : Prop :=
  aggregate procs 0 ≤ S₀ ∧ aggregate procs 1 ≤ S₀ - d ∧ aggregate procs 2 ≤ S₀ - 2 * d

def feasibleEveryDate (procs : List Process) (S₀ d : ℝ) : Prop :=
  ∀ t : ℕ, aggregate procs t ≤ S₀ - ↑t * d

theorem feasible_of_feasibleEveryDate (procs : List Process) (S₀ d : ℝ)
    (h : feasibleEveryDate procs S₀ d) : feasible procs S₀ d

def procLate : Process := fun t => if t = 3 then 100 else 0

theorem window_misses_a_late_bill :
    feasible [procLate] 10 1 ∧ ¬ feasibleEveryDate [procLate] 10 1 ∧
      aggregate [procLate] 3 > 10 - 3 * (1 : ℝ)

theorem aggregate_cons (p : Process) (ps : List Process) (t : ℕ) :
    aggregate (p :: ps) t = p t + aggregate ps t

theorem aggregate_nil (t : ℕ) : aggregate [] t = 0

def procA : Process :=
  fun t => if t = 0 then 6 else if t = 1 then 4 else if t = 2 then 1 else 0

def procB : Process :=
  fun t => if t = 0 then 3 else if t = 1 then 1 else 0

def procC : Process :=
  fun t => if t = 0 then 1 else if t = 1 then 1 else if t = 2 then 1 else 0

theorem needA_is_three_processes : ∀ t, aggregate [procA, procB, procC] t = needA t

def procD : Process :=
  fun t => if t = 0 then 4 else if t = 1 then 4 else if t = 2 then 2 else 0

def procE : Process :=
  fun t => if t = 0 then 4 else if t = 1 then 1 else 0

def procF : Process :=
  fun t => if t = 0 then 2 else if t = 1 then 1 else 0

theorem decomposition_not_unique : ∀ t, aggregate [procD, procE, procF] t = needA t

def billSq0 (procs : List Process) : ℝ := (procs.map (fun p => (p 0) ^ 2)).sum

theorem decompositions_differ : [procA, procB, procC] ≠ [procD, procE, procF]

def procG : Process :=
  fun t => if t = 0 then 6 else if t = 1 then 4 else if t = 2 then 2 else 0

def procH : Process :=
  fun t => if t = 0 then 3 else if t = 1 then 1 else if t = 2 then 1 else 0

def procI : Process :=
  fun t => if t = 0 then 1 else if t = 1 then 1 else 0

theorem needC_is_three_processes : ∀ t, aggregate [procG, procH, procI] t = needC t

theorem three_process_buffer_covered : feasible [procA, procB, procC] 12 5

theorem three_process_missed_failure_fails : ¬ feasible [procG, procH, procI] 10 3.9

theorem aggregate_noninc_step (procs : List Process) (t : ℕ)
    (h : ∀ p ∈ procs, p (t + 1) ≤ p t) : aggregate procs (t + 1) ≤ aggregate procs t

theorem aggregate_noninc_of_processes_noninc (procs : List Process)
    (h : ∀ p ∈ procs, p 1 ≤ p 0) : aggregate procs 1 ≤ aggregate procs 0

theorem rising_step_needs_a_ramping_process (procs : List Process) (t : ℕ)
    (h : aggregate procs t < aggregate procs (t + 1)) : ∃ p ∈ procs, p t < p (t + 1)

theorem rising_aggregate_needs_a_ramping_process (procs : List Process)
    (h : aggregate procs 0 < aggregate procs 1) : ∃ p ∈ procs, p 0 < p 1
```

`needA` and `needC` are the two schedules from `Econ/Pipeline.lean`, so the first and third results
are what make section 9's counterexamples structural rather than stipulated.
`aggregate_cons` and `aggregate_nil` are housekeeping about sums, labelled as such.

Axiom set of all fourteen: `propext, Classical.choice, Quot.sound`.

</details>

## 11. One ruler, two scarce things: why a labour-time ledger cannot work

Mises's 1920 essay on socialist calculation is usually remembered for a political conclusion.
At this point in the essay his argument is a measuring argument — that reading is our reading, not
a theorem, and the essay is not only that: it also contains the ownership inference, quoted below so
nobody thinks we lost it. The measuring part is the part we can check, so we wrote it down using his
own numbers.

He asks you to imagine two goods, P and Q. Each takes **ten hours of socially necessary
labour**. But P is made from 2 units of a raw material and 8 hours of work; Q from 1 unit of
the same material and 9 hours, and a unit of that material itself costs an hour to produce.
The labour ledger therefore enters them identically. Mises: "In terms of labor P and Q are
equivalent, but in value terms P is more valuable than Q. **The former is false**."

Why false? Because the material is scarce. Give the economy 9 hours of labour and exactly 1
unit of the material, and Q can be made while P cannot. Two lines the ledger writes the same
way have different consequences in the world.

**The theorem is the general shape of that accident.** If a score — any score, on anything —
gives two possibilities the same number while feasibility separates them, then *no test
written on the number* decides feasibility. Not "no good test": no test at all, because a test
that reads only the score must answer the two cases the same way. Mises's P and Q are one
instance of that with his numbers, and his own named second defect (counting hours without
distinguishing skilled from unskilled) is another instance of the same theorem. One derivation
covers both.

His second complaint got sharper in the checking. The word Mises uses for the exchange rate a
planner would have to assume between skilled and unskilled hours is "arbitrary" — and arbitrary
is a quantifier. So the theorem now fixes *no* ratio: whatever positive rate you choose between
the two kinds of hour, there is a job the economy can do and a job it cannot that come to exactly
the same weighted hour count. Our first version only refuted the one-for-one count.

The other half is proved too, in the direction that is actually true. If the second factor is
**absent from every candidate**, then on those candidates the labour number decides: feasibility
there is a test on hours and nothing else. That is the whole of the positive direction we prove, and
we say plainly that it is thin — unfolding two definitions and some arithmetic. What earns its place
is the scope, because the same test is simply wrong for candidates that do use the material: at the
supplies below, a bundle needing no work and 2 units of material passes the hours test and fails the
test of what exists. And the exact condition under which any
score suffices is proved as an if-and-only-if: the score works precisely when feasibility never
varies inside a tie. That condition is not ours: mathlib already knows it, as
`Function.FactorsThrough` and `Function.factorsThrough_iff`, and we checked those names exist in the
mathlib version this repository pins before writing the sentence. Our proof is the axiom-free one;
the fact is theirs. What is ours is putting *that* condition where a slogan used to be. That is the
honest version of the slogan "a one-factor metric works when
one factor binds" — a slogan this repository used to carry, and retired: our own
[`docs/citations.md`](docs/citations.md) §4d shows that in Mises's own accounting the material
factor is binding *and* pays no rent at once, so "which factor binds" cannot be the condition
his example needs. What his example really needs is a scarce thing that earns a rent — and here we can be exact
about it instead of apologetic. Put a price ρ on the raw material and value each good by its
hours plus ρ per unit of material: then P is worth more than Q **exactly when ρ exceeds 1**. The
gap between them is precisely ρ − 1, so the ranking Mises asserts is a positive scarcity rent and
nothing else — and the plain labour clock he is criticizing is the special case ρ = 1, where the
gap closes and the two look equal. What this file still does not model is how such a rent could
ever be *formed* where there is no market to form it in.

Two things this file does **not** say. It does not prove Mises's claim that P is worth more than
Q *unconditionally*: `valueAt` is defined here and `rent_restores_the_ranking` does compare the
two, but the comparison holds only when ρ exceeds 1. And **no statement in it
mentions ownership** — not private, not public. Mises does make the ownership move, and it is
not some later historical step: it is in this same essay, two pages before the example above —
"Exchange relations between production goods can only be established on the basis of private
ownership of the means of production." That step is not in this theorem and is not defended
anywhere in this repository; the map's §4 keeps the two apart on purpose, and the quotation is
here so nobody thinks we forgot it.

<details>
<summary><b>Exact statement and axioms (11 results)</b></summary>

File: [`Econ/Calculation.lean`](Econ/Calculation.lean). `Bundle`, `fits`, `embodied`, `P`, `Q`, `S₀`, `Mix`, `hours`, `fitsMix` and the two task mixes are definitions; the 11 theorems below
are the counted results. `metric_decides_iff_constant_on_fibres` is the load-bearing one and
`no_metric_only_criterion` is derived from it rather than proved a second time.

Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

**Axioms:** eight of the eleven use **no axioms at all** — the whole calculation is decidable
arithmetic on naturals plus one Leibniz step. `hours_number_decides_the_material_free_slice` needs
`propext`, and the two results added last (`no_skill_ratio_decides_quality_scarcity`,
`rent_restores_the_ranking`) need `propext, Classical.choice, Quot.sound`.

```lean
structure Bundle where
  labour : ℕ
  mat : ℕ

def fits (S : Bundle) (x : Bundle) : Prop :=
  x.labour ≤ S.labour ∧ x.mat ≤ S.mat

def embodied (mu : ℕ) (x : Bundle) : ℕ := x.labour + mu * x.mat

/- The stipulation lives in the parameter, not in a theorem: Mises writes that a unit of `a`
"is produced by an hour's socially necessary labor" (printed p. 28), which is `mu = 1` above. An
earlier draft of this file carried it as `theorem unit_of_a_costs_one_hour : embodied 1 ⟨0, 1⟩ = 1
:= rfl`, which is a definitional unfolding of a definition we wrote and establishes nothing about
him; it is gone, and this note is where the transcription is recorded. -/

theorem metric_decides_iff_constant_on_fibres {α : Type} (feas : α → Prop) (metric : α → ℕ) :
    (∃ c : ℕ → Prop, ∀ x, feas x ↔ c (metric x)) ↔
      (∀ x y, metric x = metric y → (feas x ↔ feas y))

theorem no_metric_only_criterion {α : Type} (feas : α → Prop) (metric : α → ℕ)
    (x y : α) (hmetric : metric x = metric y) (hx : feas x) (hy : ¬ feas y) :
    ¬ ∃ c : ℕ → Prop, ∀ z, feas z ↔ c (metric z)

theorem hours_number_decides_the_material_free_slice (S x : Bundle) (hxmat : x.mat = 0) :
    fits S x ↔ embodied 1 x ≤ S.labour

def P : Bundle := ⟨8, 2⟩

def Q : Bundle := ⟨9, 1⟩

theorem mises_PQ_equivalent_in_labour_terms :
    embodied 1 P = 10 ∧ embodied 1 Q = 10

theorem mises_PQ_differ_in_material : Q.mat < P.mat

def S₀ : Bundle := ⟨9, 1⟩

theorem pq_feasibility_differs_at_S₀ : fits S₀ Q ∧ ¬ fits S₀ P

theorem labour_metric_cannot_decide_material_scarcity :
    ¬ ∃ c : ℕ → Prop, ∀ z, fits S₀ z ↔ c (embodied 1 z)

structure Mix where
  skilled : ℕ
  plain : ℕ

def hours (m : Mix) : ℕ := m.skilled + m.plain

def fitsMix (S : Mix) (m : Mix) : Prop :=
  m.skilled ≤ S.skilled ∧ m.plain ≤ S.plain

def lightOnSkill : Mix := ⟨0, 10⟩

def heavyOnSkill : Mix := ⟨10, 0⟩

def S₁ : Mix := ⟨5, 10⟩

theorem equal_hours_unequal_executability :
    hours lightOnSkill = hours heavyOnSkill ∧
      fitsMix S₁ lightOnSkill ∧ ¬ fitsMix S₁ heavyOnSkill

theorem hours_metric_cannot_decide_quality_scarcity :
    ¬ ∃ c : ℕ → Prop, ∀ m, fitsMix S₁ m ↔ c (hours m)

theorem no_skill_ratio_decides_quality_scarcity (κ : ℕ) (hκ : 0 < κ) :
    ¬ ∃ c : ℕ → Prop, ∀ m : Mix, fitsMix S₁ m ↔ c (κ * m.skilled + m.plain)

def valueAt (ρ : ℝ) (b : Bundle) : ℝ := (b.labour : ℝ) + ρ * (b.mat : ℝ)

theorem rent_restores_the_ranking (ρ : ℝ) : valueAt ρ P > valueAt ρ Q ↔ 1 < ρ
```
</details>

## 12. Counting the same surplus three times

This one is an economist correcting his predecessor with arithmetic — arithmetic alone, which is
why it is the one passage in this part of the literature we could check line by line rather than
argue about. Friedrich von Wieser, *Natural Value* (1889), Book
III, printed pp. 83–85.

Three productive elements sit in the best combination available to them, which returns **10**.
Employed separately in other groups they would earn 3 each, so **9** between them. The combination
therefore beats the sum of the parts' outside options by exactly **1** — a surplus that belongs to
the combination, not to any one element.

Now ask what each element is worth, and answer the way Wieser says the method answers: measure it
by what you would lose if you lost it. Whose method it actually was is a question about a different
book, and the file says so about itself. Lose one element and the combination is destroyed, costing 10,
but the other two still earn their 3 each elsewhere, so 6 comes back. The loss is **4**. Wieser:
"and this is true indifferently of any of the three goods. **12, then, is the value of the three
taken together. But this is impossible**, since, when most profitably employed, they can give only a
return of 10."

His diagnosis is one line of bookkeeping: the surplus belongs to the whole, and the procedure hands a
copy of it to each element. Our theorem states what that misplacement costs. Since every element's
re-employment appears inside `n − 1` different losses, reckoning each element by its own loss lands
**(n − 1) copies of the surplus too high** — so long as the combination really does beat the outside
options, which is Wieser's hypothesis that the best plan was the one chosen. Three elements, surplus
1, "two units too many," which is his phrase and now our arithmetic.

The sharper part is that this is not a blanket condemnation. Our if-and-only-if says the method is
exact **precisely when there is one element or no surplus to divide** — so the failure is not
sloppiness but a missing condition, and the condition is exactly whether anything is left over after
the elements are split up.

Wieser's separate complaint on the facing page comes out as a theorem too. What he *asserts* is an
invariance: two people in identical circumstances, agreeing about the best arrangements, "must
obviously ascribe precisely the same value to their productive possessions, although one of them
should have something better to fall back upon." What he *reports* of the method is that it breaks
the invariance, and that reported half is the theorem: the reckoning falls as outside options
improve, so it cannot satisfy his invariance. The invariance itself is a claim about value, and
nothing here states or refutes it.

**Then we parameterized our own result, and the parameter bit back.** Every theorem above charges
the *whole* return of 10 to each breakage: lose one element, the combination is destroyed. So we let
a share of the return survive each breakage and asked what the over-count actually needs. The answer
is exact — the reckoning lands above the return precisely when the surviving shares together fall
short of the `(n − 1)` copies of the surplus — and its equality companion says when it lands exactly
on it (`rho ≡ 2/3` on his numbers, exact with a positive surplus).

Three things this bought, and one it cost. It bought the exact condition. It bought
`survival_at_the_surplus_is_the_outside_total`: choose each survivor to be worth the surplus — which
on his numbers *is* one unit — and the reckoning stops being a finding at all and becomes the outside
total, which is below the return by the very assumption that makes the surplus positive. And it
bought the uncomfortable direction: Wieser writes that removing one cooperating good "deprive[s] the
others also of a portion of their effect", and shortening each survivor's outside option by more than
1/6 puts the reckoning back above 10 (`outside_options_shrinking_restores_the_excess`). Which
parameter you let move decides whether the method over-values or under-values.

What it cost is this page's earlier claim that "the direction of his complaint flips". His complaint,
in his own footnote, is the undivided residue counted three times instead of once — the `(n − 1)`
copies — and the file's own `lossImputation_excess_with_residual` keeps those copies for every
surviving share. Letting things survive changes the sign of (reckoning − return) and leaves his
miscount in place. A review caught both that and a second over-claim of ours: the p. 82 sentence about
"only a portion of the return" is about how much depends on *one* element, and says nothing about
whether dissolving all three at once is rare. Both are retracted in `docs/citations.md`.

Two limits stated in the file itself. It formalizes **Wieser's account of Menger's method**, not
Menger's own book — whether the *Principles* really reckons the residue to each factor is a question
about a different text, and every name in our file is deliberately neutral about whose method it
describes. And Wieser's own remedy — value by "that which is secured by its possession" rather than
by loss — is quoted but not encoded, because this passage does not say how to carry it out. He does
write a procedure elsewhere: the simultaneous equations of section 14. Nothing here shows his
positive theory is right; it shows his predecessor's procedure cannot be, on the arrangements the
refutation is about.

<details>
<summary><b>Exact statement and axioms (19 results)</b></summary>

File: [`Econ/LossImputation.lean`](Econ/LossImputation.lean). `elementLoss`, `lossImputationTotal`,
`wieserOutside`, `elementLossWithResidual`, `lossImputationTotalWithResidual` and `wieserResidual`
are definitions; the 19 theorems are the counted results. `sum_erase_eq_total_sub` is bookkeeping:
its proof is one line of mathlib (`Finset.sum_erase_eq_sub`, the `to_additive` sibling of
`prod_erase_eq_div`). The earlier sentence on this page said the pinned library has no such lemma --
that was my grep's limitation, not the library's, and the retraction is on the record in
`docs/citations.md`. **All 19 results rest on `propext, Classical.choice, Quot.sound` and nothing
else**; no analysis, no topology and no probability enters, and the only order facts used are
comparisons of finite sums. The residual-return results are the same bookkeeping with one more sum
in it.

Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
def elementLoss (n : ℕ) (R : ℝ) (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  R - ∑ j ∈ Finset.univ.erase i, w j

def lossImputationTotal (n : ℕ) (R : ℝ) (w : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, elementLoss n R w i

theorem sum_erase_eq_total_sub (n : ℕ) (w : Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.erase i, w j = ∑ j : Fin n, w j - w i

theorem lossImputationTotal_eq (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w = (n : ℝ) * R - ((n : ℝ) - 1) * ∑ j : Fin n, w j

theorem lossImputation_excess_eq_pred_mul_surplus (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w - R = ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j)

theorem lossImputation_exceeds_return (n : ℕ) (R : ℝ) (w : Fin n → ℝ)
    (hn : 2 ≤ n) (hR : ∑ j : Fin n, w j < R) : R < lossImputationTotal n R w

theorem lossImputation_exact_iff (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotal n R w = R ↔ (n = 1 ∨ R = ∑ j : Fin n, w j)

theorem less_fallback_higher_valuation (n : ℕ) (R : ℝ) (w₁ w₂ : Fin n → ℝ)
    (hn : 2 ≤ n) (h : ∑ j : Fin n, w₂ j < ∑ j : Fin n, w₁ j) :
    lossImputationTotal n R w₁ < lossImputationTotal n R w₂

def wieserOutside : Fin 3 → ℝ := fun _ => 3

theorem wieser_outside_return : ∑ j : Fin 3, wieserOutside j = 9

theorem wieser_surplus_is_one : (10 : ℝ) - ∑ j : Fin 3, wieserOutside j = 1

theorem wieser_loss_per_element (i : Fin 3) : elementLoss 3 10 wieserOutside i = 4

theorem wieser_total_is_twelve : lossImputationTotal 3 10 wieserOutside = 12

theorem wieser_excess_is_two : lossImputationTotal 3 10 wieserOutside - 10 = 2

def elementLossWithResidual (n : ℕ) (R : ℝ) (w : Fin n → ℝ) (rho : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  R - rho i - ∑ j ∈ Finset.univ.erase i, w j

def lossImputationTotalWithResidual (n : ℕ) (R : ℝ) (w : Fin n → ℝ)
    (rho : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, elementLossWithResidual n R w rho i

theorem lossImputationTotalWithResidual_eq (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    lossImputationTotalWithResidual n R w rho
      = (n : ℝ) * R - ((n : ℝ) - 1) * ∑ j : Fin n, w j - ∑ j : Fin n, rho j

theorem lossImputation_excess_with_residual (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    lossImputationTotalWithResidual n R w rho - R
      = ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j) - ∑ j : Fin n, rho j

theorem lossImputation_exceeds_return_with_residual_iff (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    R < lossImputationTotalWithResidual n R w rho
      ↔ ∑ j : Fin n, rho j < ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j)

theorem lossImputation_equals_return_with_residual_iff (n : ℕ) (R : ℝ) (w rho : Fin n → ℝ) :
    lossImputationTotalWithResidual n R w rho = R
      ↔ ∑ j : Fin n, rho j = ((n : ℝ) - 1) * (R - ∑ j : Fin n, w j)

theorem survival_at_the_surplus_is_the_outside_total (n : ℕ) (R : ℝ) (w : Fin n → ℝ) :
    lossImputationTotalWithResidual n R w (fun _ => R - ∑ j : Fin n, w j)
      = ∑ j : Fin n, w j

def wieserResidual : Fin 3 → ℝ := fun _ => 1

theorem wieser_residual_total_is_nine :
    lossImputationTotalWithResidual 3 10 wieserOutside wieserResidual = 9

theorem wieser_residual_understates_return :
    lossImputationTotalWithResidual 3 10 wieserOutside wieserResidual < 10

theorem outside_options_shrinking_restores_the_excess (δ : ℝ) (h : (1 : ℝ) / 6 < δ) :
    (10 : ℝ) < lossImputationTotalWithResidual 3 10 (fun _ => 3 - δ) wieserResidual
```
</details>

## 13. The least important use sets the price of every unit

This is the move that started the marginalist revolution, and it arrives as a question about a farmer
with a bin of grain. Carl Menger, *Principles of Economics* (1871), chapter II, printed pp. 130–133;
the free-good discussion a few pages later, pp. 139–140.

Menger lets the farmer's needs for grain run from the most important to the least, and describes them
in his own words as "ranging from an importance of 10 to an importance of 1". Ten units would cover
every one of them. He has seven. So what is *one* of those seven bushels worth to him?

Not the most important thing the grain does. With six bushels he would still cover the six most
important needs, so the thing he would actually give up is the seventh — the least important need he
currently covers at all. That is the whole idea, and Menger states it as the law: the value of any
part of the stock "is equal to the importance to him of the satisfactions of least importance among
those assured by the whole quantity." With seven units that is the use he labelled 4, and he says the
number out loud.

Then he states three more cases without changing anything else: with **5** units each unit is worth
**6**; with **3** units, **8**; with a **single** unit, **10**. Four sentences in a row, each one
asserted. Our question was whether those four numbers can be *computed* from a single construction
instead of stipulated four times.

They can. The construction is only what he already described. Line his needs up by importance. With
`Q` units he secures the `Q` most important satisfactions — that is his rule for how an economizer
spends anything, "they will first satisfy... those needs whose satisfaction has the greatest
importance... any further remainder will be applied consecutively to the satisfaction of needs that
come next in degree of importance." Now ask his question, which is his own operational test: which
satisfaction would go unattained with one unit fewer? Subtract the set he could secure at `Q − 1` from
the set he secures at `Q`; whatever is left over is what the unit is worth. Run that on his four
quantities and the definition returns **4, 6, 8, 10**. Same code path for all four. And it keeps
going where he stops: at any quantity from 1 to 10 it returns eleven minus the number of units.

The second result is the one that decides how Menger should be modelled at all. His 10, 9, 8, ... are
*labels for the order*, not amounts of some stuff called utility — our own program map flagged that
distinction years before we had a theorem about it. Here it is as a theorem: relabel the importance of
every need by **any** strictly increasing scheme whatsoever — 10..1, or 1, 2, 4, 7, 11, ..., or
1000, 900, 800, ... — and the set of needs the greedy rule secures is identical, unit for unit. The
answer the rule gives therefore carries no information beyond the ordering. Which is exactly why
handing Menger a smooth utility function is a change of theory: such a model can answer questions
("how much more important is this than that?") whose answers his procedure throws away, and then
attributes them to him.

The free good comes out of the same definition, and as an if and only if. A unit has positive value
**exactly** when the holder has at least one unit and no more than there are needs to serve. One unit
more than the number of needs and the value is zero — which is his explanation of why "a pound of
drinking water has no value whatsoever to us under ordinary circumstances": no human need would go
unsatisfied if you could not command that particular pound. His own desert counterexample (a
traveller's pound of water worth more than a pound of gold) is not a hole in the rule; it is a change
of needs, which our model represents by changing the need set rather than by softening the law. The
file says this instead of quietly tidying it.

Three things are ours and are labelled as ours in the file header. The formula "eleven minus the
quantity" is our extrapolation from his four cases plus his rule — he never writes it. The comparison
of the *total* value of two stocks is ours; he never compares stocks. And the ten needs with
importances 10 down to 1 are his stipulation for this one example, so nothing here claims that needs
come in tens or that the labels are evenly spaced. What is not in the file at all: prices, exchange,
other people, and money. This is one person and one good. Menger's price theory is later in the same
chapter, and it is a separate row in our program map.

<details>
<summary><b>Exact statement and axioms (10 results)</b></summary>

File: [`Econ/MarginalValue.lean`](Econ/MarginalValue.lean). `greedySet`, `needRank`, `secured`, `forgoneWithOneFewer` and `unitValue` are definitions — the last four build Menger's own operational
question, "what would be unattained with one unit fewer"; the 10 theorems are the counted results.
`secured_eq_univ_of_ge` and `forgone_eq_singleton` are the two set identities that make the numerals
computable rather than asserted, and they are stated as lemmas so the singleton step is checked and
not assumed. **All 10 results rest on `propext, Classical.choice, Quot.sound` and nothing else**; no
analysis, no probability, no economics beyond the greedy selection itself.

Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
def greedySet {α : Type} [Fintype α] [LinearOrder α]
    (importance : α → ℕ) (Q : ℕ) : Finset α :=
  Finset.filter (fun a => (Finset.univ.filter (fun b => importance b > importance a)).card < Q)
    Finset.univ

theorem greedySet_invariant_under_strictMono {α : Type} [Fintype α] [LinearOrder α]
    (importance : α → ℕ) (φ : ℕ → ℕ) (hφ : StrictMono φ) (Q : ℕ) :
    greedySet (fun a => φ (importance a)) Q = greedySet importance Q

def needRank : Fin 10 → ℕ := fun k => 10 - k.val

def secured (Q : ℕ) : Finset (Fin 10) :=
  Finset.filter (fun k : Fin 10 => k.val < Q) Finset.univ

def forgoneWithOneFewer (Q : ℕ) : Finset (Fin 10) :=
  secured Q \ secured (Q - 1)

def unitValue (Q : ℕ) : ℕ := (forgoneWithOneFewer Q).sum needRank

theorem seven_units_secures_seven : (secured 7).card = 7

theorem menger_value_table :
    unitValue 7 = 4 ∧ unitValue 5 = 6 ∧ unitValue 3 = 8 ∧ unitValue 1 = 10

theorem secured_eq_univ_of_ge (Q : ℕ) (h : 10 ≤ Q) : secured Q = Finset.univ

theorem forgone_eq_singleton (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 10) :
    forgoneWithOneFewer Q = {⟨Q - 1, by omega⟩}

theorem unit_value_eq (Q : ℕ) (h1 : 1 ≤ Q) (h2 : Q ≤ 10) : unitValue Q = 11 - Q

theorem unit_value_positive_iff (Q : ℕ) : 0 < unitValue Q ↔ 1 ≤ Q ∧ Q ≤ 10

theorem unit_value_of_surplus : unitValue 11 = 0

theorem unit_value_strictly_decreasing {Q₁ Q₂ : ℕ} (h1 : 1 ≤ Q₁) (hQ : Q₁ < Q₂) (h2 : Q₂ ≤ 10) :
    unitValue Q₂ < unitValue Q₁

theorem menger_total_value_rises_as_supply_falls :
    5 * unitValue 5 > 7 * unitValue 7
```
</details>

## 14. Every bill paid in full: Wieser's system of imputation

Section 12 is Wieser saying that a popular way of valuing cooperating things — ask each one what
the whole would lose without it — adds up to more than the product is worth. This section is his
replacement, and it is the most concrete thing he writes: three equations, three unknowns, and an
answer.

His setup is a farmer's ledger rather than a theory of the firm. Three productive powers are at
work in three combinations; each combination's joint output is worth a known amount — 100, 290
and 590. The unknowns are what each power contributes: call them x, y and z. He writes the
equations down himself, in print, and announces the solution: x = 40, y = 60, z = 70.

**What we checked.** First, that his own numbers are right: multiply his coefficients by his own
triple and each combination's bill comes to exactly the value of its output — 100, 290, 590, no
residue. That is his sentence "the sum of all the productive contributions exactly exhausts the
value of the total return", checked instead of asserted. Second, that he was entitled to write a
single answer rather than a family of them: the determinant of his three equations is −22, which
is not zero, and so exactly one assignment of values works. We prove the uniqueness by ordinary
elimination rather than by quoting an inverse, so a reader can follow the argument: his three
bills force z to be 70, and then x and y follow.

**Why the second half matters more than the first.** Exhaustion is easy to demand; determination
is the hard part. So we also do the case he warns about and does not compute: one combination,
two unknowns, bill of 100. Then 40-and-60 pays the bill in full, and so does 50-and-50, and so
does every other split. When there are fewer bills than unknowns the accounts close perfectly and
tell you nothing about who earned what. His rule is that there must be at least as many equations
as unknowns, and this is what the rule buys.

**One correction to the text we read.** The scan of the 1893 translation mis-scans his middle
equation, and taken literally the three equations give x = −60, y = 160, z = −10 — not the answer
he prints on the next line. The editor's preface in the same volume states the same example with
the readable coefficient, so the middle equation is as it should be, and it is the corrected
reading that we check.

**What this does not establish.** His next sentence after the rule is that the condition "is
certainly fulfilled" — that in the real field of production there are always enough distinct
combinations to pin down every factor's share. That is a claim about the world, and nothing here
touches it; we prove uniqueness for his three displayed equations and nothing larger. And he
himself grants a page later that "calculation can rarely be made so exactly, and never so
comprehensively" — the system is an ideal of determination, not a working procedure.

<details>
<summary><b>Exact statement and axioms (4 results)</b></summary>

File: [`Econ/ImputationSystem.lean`](Econ/ImputationSystem.lean). Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
def A : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(1 : ℝ), 1, 0; 2, 0, 3; 0, 4, 5]

def b : Fin 3 → ℝ := ![100, 290, 590]

def wieserSolution : Fin 3 → ℝ := ![40, 60, 70]

theorem wieser_system_satisfied : A.mulVec wieserSolution = b

theorem A_det_is_neg_twenty_two : A.det = -22

theorem imputation_unique (v : Fin 3 → ℝ) (hv : A.mulVec v = b) : v = wieserSolution

def C : Matrix (Fin 1) (Fin 2) ℝ := !![(1 : ℝ), 1]

def c : Fin 1 → ℝ := ![100]

theorem one_equation_never_determines :
    ∃ v w : Fin 2 → ℝ, C.mulVec v = c ∧ C.mulVec w = c ∧ v ≠ w
```

</details>

## 15. How many bits must an efficient protocol carry

Result 3 shows that any procedure reliably reaching efficient allocations must carry
supporting prices. Proposition 2 of the same Nisan–Segal paper asks the next question: how
much information must those price-carrying messages contain? This file proves the paper's
finite (bit) branch of that lower bound, in the setting the counting argument needs. The
counting results quantify over agents holding *different* kinds of private information —
Corollary 1's "for each `u₁ ∈ U₁` there is a dual `u₂ ∈ U₂`" — which the single shared type
space of `Econ/Prices.lean` forces to be equal. `Econ/PriceBits.lean` is that
generalization: a protocol whose acceptance sets are indexed per agent, `V : N → Type`.

The argument is the paper's own, in its own order. A *normalized* state space is one in which
two states between which every agent's utility differs only by a constant are the same state.
On such a space the states at which every allocation is efficient — total surplus constant
across allocations, the paper's `U*` — form a *fooling set*: Lemma 1 shows no two distinct
states of `U*` can share supporting prices. Proposition 1 then forces distinct states to
receive distinct messages, so the message correspondence restricted to `U*` has an injective
selection, and the protocol uses at least `|U*|` distinct messages. For a finite message
alphabet that is `prop2_card_bound`: the message space has at least `|U*|` elements, which
read information-theoretically means an efficient protocol transmits at least `log|U*|` bits.

Two scope limits, both load-bearing and both stated in the file. First, the quantitative form
of the paper's normalization (a sup-norm inequality) reaches us through a lossy text extraction
that drops its mathematical glyphs, so it is recorded as a ⚠ reconstruction in
`docs/citations.md` and is deliberately not encoded; what Lemma 1's proof consumes is the
normalization's prose consequence — that two distinct states cannot differ only by a per-agent
constant — carried as the named hypothesis `NormalizedStates`, visible in every theorem that
uses it and listed in `docs/ledger.md`. Second, the infinite-message (dimension) branch —
"otherwise the dimension of its message space is at least `dim U*`" — is a different statement
and is not claimed here; the exact communication burden for `N > 2` remains open in the
publisher's own text.

Prior art was checked before encoding (2026-12-10): no machine-checked proof of the §4 counting
results was found in Lean, Rocq/Coq, or Isabelle outside this repository, which had already
machine-checked Proposition 1; the MathEconLib and LeanEconomics libraries contain no
communication-complexity results; archive.org returns zero hits for the topic; and a search of
X surfaced nothing relevant. The searches are logged in `docs/citations.md`.

<details>
<summary><b>Exact statement and axioms (11 results)</b></summary>

File: [`Econ/PriceBits.lean`](Econ/PriceBits.lean). Every declaration the file makes is listed below -- its signature as the file states it, with proof bodies dropped, as they are in every fold-out here. The type parameters `K` and `N`, the per-agent type spaces `V : N → Type`, and the message space `M`, with their finiteness instances, are section variables declared at the top of the file.

```lean
def Efficient (u : N → K → ℝ) (k : K) : Prop :=
  ∀ k' : K, ∑ i : N, u i k' ≤ ∑ i : N, u i k

def PriceEquilibrium (u : N → K → ℝ) (p : N → K → ℝ) (k : K) : Prop :=
  (∀ i : N, ∀ k' : K, u i k' - p i k' ≤ u i k - p i k) ∧
    (∀ k' : K, ∑ i : N, p i k' ≤ ∑ i : N, p i k)

structure HProtocol (N K : Type) (V : N → Type) (M : Type) where
  /-- `Λᵢ(vᵢ)`: the messages agent `i` finds acceptable at his own type. -/
  accept : (i : N) → V i → Set M
  /-- `h : M → K`, the allocation announced at each message. -/
  outcome : M → K

def profile (valuation : (i : N) → V i → K → ℝ) (u : (i : N) → V i) : N → K → ℝ :=
  fun i => valuation i (u i)

def accepted (P : HProtocol N K V M) (u : (i : N) → V i) : Set M :=
  { m | ∀ i : N, m ∈ P.accept i (u i) }

def hasExistence (P : HProtocol N K V M) : Prop :=
  ∀ u : (i : N) → V i, (accepted P u).Nonempty

def fibre (P : HProtocol N K V M) (i : N) (m : M) : Set (V i) :=
  { v | m ∈ P.accept i v }

def netValue (valuation : (i : N) → V i → K → ℝ) (i : N) (v : V i) (k khat : K) : ℝ :=
  valuation i v k - valuation i v khat

def netValueAt (valuation : (i : N) → V i → K → ℝ) (i : N) (k khat : K) : V i → ℝ :=
  fun v => netValue valuation i v k khat

noncomputable def messagePrices (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) : N → K → ℝ :=
  fun i k => sSup (netValueAt valuation i k (P.outcome m) '' fibre P i m)

theorem fibre_finite (P : HProtocol N K V M) (i : N) (m : M) :
    (fibre P i m).Finite

theorem messagePrices_announced_eq_zero (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) (i : N) (v : V i)
    (hv : v ∈ fibre P i m) :
    messagePrices P valuation m i (P.outcome m) = 0

theorem messagePrices_individual_optimal (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) (u : (i : N) → V i)
    (hm : m ∈ accepted P u) (i : N) (k' : K) :
    valuation i (u i) k' - messagePrices P valuation m i k' ≤
      valuation i (u i) (P.outcome m) - messagePrices P valuation m i (P.outcome m)

theorem messagePrices_attained (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M) (i : N) (k : K)
    (v : V i) (hv : v ∈ fibre P i m) :
    ∃ w ∈ fibre P i m,
      messagePrices P valuation m i k = netValue valuation i w k (P.outcome m)

theorem sum_messagePrices_le_zero (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ) (m : M)
    (hreal : ∀ (u : (i : N) → V i), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (hv : ∀ i : N, ∃ v, v ∈ fibre P i m) (k : K) :
    ∑ i : N, messagePrices P valuation m i k ≤ 0

theorem prop1_onlyIf (P : HProtocol N K V M)
    (valuation : (i : N) → V i → K → ℝ)
    (hreal : ∀ (u : (i : N) → V i) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m))
    (u : (i : N) → V i) (m : M) (hm : m ∈ accepted P u) :
    PriceEquilibrium (profile valuation u) (messagePrices P valuation m) (P.outcome m)

def NormalizedStates (valuation : (i : N) → V i → K → ℝ) : Prop :=
  ∀ u u' : (i : N) → V i,
    (∀ i : N, ∃ c : ℝ, ∀ k : K, valuation i (u' i) k - valuation i (u i) k = c) →
    u = u'

def star (valuation : (i : N) → V i → K → ℝ) : Set ((i : N) → V i) :=
  { u | ∀ k k' : K, ∑ i : N, valuation i (u i) k = ∑ i : N, valuation i (u i) k' }

lemma eq_of_le_of_sum_eq {ι : Type} [Fintype ι] {f g : ι → ℝ}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, f i = ∑ i, g i) : ∀ i, f i = g i

lemma netPrice_const (valuation : (i : N) → V i → K → ℝ)
    (s : (i : N) → V i) (hs : s ∈ star valuation)
    (p : N → K → ℝ) (khat : K)
    (h1 : ∀ i k', profile valuation s i k' - p i k' ≤ profile valuation s i khat - p i khat)
    (h2 : ∀ k', ∑ i, p i k' ≤ ∑ i, p i khat) :
    ∀ i k, valuation i (s i) k - p i k = valuation i (s i) khat - p i khat

lemma lemma1 (valuation : (i : N) → V i → K → ℝ) (hNorm : NormalizedStates valuation)
    (u u' : (i : N) → V i) (hu : u ∈ star valuation) (hu' : u' ∈ star valuation)
    (hne : u ≠ u') :
    ¬ ∃ (p : N → K → ℝ) (khat : K),
      PriceEquilibrium (profile valuation u) p khat ∧
      PriceEquilibrium (profile valuation u') p khat

theorem prop2_injective_selection (valuation : (i : N) → V i → K → ℝ)
    (hNorm : NormalizedStates valuation)
    (P : HProtocol N K V M) (hex : hasExistence P)
    (hreal : ∀ (u : (i : N) → V i) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m)) :
    ∃ sel : { u // u ∈ star valuation } → M,
      (∀ x, sel x ∈ accepted P x.1) ∧ Function.Injective sel

theorem prop2_card_bound [Fintype M] (valuation : (i : N) → V i → K → ℝ)
    (hNorm : NormalizedStates valuation)
    (P : HProtocol N K V M) (hex : hasExistence P)
    (hreal : ∀ (u : (i : N) → V i) (m : M), m ∈ accepted P u →
      Efficient (profile valuation u) (P.outcome m)) :
    Nat.card { u // u ∈ star valuation } ≤ Nat.card M
```

Axiom set of all eleven counted results: `propext, Classical.choice, Quot.sound`.
</details>

## 16. Every finite zero-sum game has a saddle point in mixed strategies

Von Neumann's 1928 minimax theorem is the foundation of game theory: in any finite
two-player zero-sum game — any payoff matrix, any finite number of moves per side —
there is a pair of probability mixes over pure moves, one for each player, such that
neither player can improve their expected payoff by switching unilaterally. The row
player's best guaranteed outcome equals the column player's worst allowed outcome, and
the saddle point achieves both.

This file is not a new theorem, and it does not claim to be one. Von Neumann proved it
in 1928, and mathlib's `Mathlib/Topology/Sion.lean` formalizes Sion's general minimax
theorem. What was missing, and what this file supplies, is the finite matrix-game
specialization with a simplex that fits Sion's `Set`-based hypotheses: mathlib's
point-set simplex is deprecated at this pin, and its replacement is a type of formal
convex combinations rather than a `Set`, so Sion cannot consume it directly. The file
therefore defines its own `mixed n` simplex (the `mixed` and `pay` definitions are those
of `drafts/SimplexSpike.lean`, verbatim), proves it convex, nonempty and compact,
verifies Sion's four analytic obligations on the bilinear payoff, and instantiates the
fixed-point theorem.

Why it is in a repository about economics: game theory is the language in which the
money and equilibrium questions are posed. `Econ/Medium.lean` formalizes the rules of
the Kiyotaki–Wright search game; any future existence result for that game, or for the
equilibrium objects the Austrian program keeps reaching for, stands on a minimax
theorem of exactly this kind. This file is that foundation, machine-checked.

What it does not claim: the theorem is classical, and the value here is the certificate,
not the discovery. It contains no economic claim beyond game theory — no money, no
prices, no institutions — and it says nothing about whether real players behave as if
they found such a saddle point.

<details>
<summary><b>Exact statement and axioms (14 results)</b></summary>

File: [`Econ/Minimax.lean`](Econ/Minimax.lean). The dimensions `m` and `n` are section
variables (`variable {m n : ℕ}`); `mixed` and `pay` are the two definitions, and the
remaining fourteen declarations are the counted theorems. Every declaration the file
makes is listed below -- its signature as the file states it, with `@`-attribute lines
and proof bodies dropped, as they are in every fold-out here.

```lean
noncomputable def mixed (n : ℕ) : Set (Fin n → ℝ)

noncomputable def pay {m n : ℕ} (A : Fin m → Fin n → ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) : ℝ

theorem nonempty_mixed (n : ℕ) [NeZero n] : (mixed n).Nonempty

theorem convex_mixed (n : ℕ) : Convex ℝ (mixed n)

theorem compact_mixed (n : ℕ) : IsCompact (mixed n)

theorem pay_eq_dot (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (x : Fin m → ℝ) :
    pay A x y = ∑ i : Fin m, x i * ∑ j : Fin n, A i j * y j

theorem pay_eq_dot_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    pay A x y = ∑ j : Fin n, (∑ i : Fin m, x i * A i j) * y j

theorem pay_left_combo (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (x1 x2 : Fin m → ℝ)
    (a b : ℝ) :
    pay A (a • x1 + b • x2) y = a * pay A x1 y + b * pay A x2 y

theorem pay_right_combo (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y1 y2 : Fin n → ℝ)
    (a b : ℝ) :
    pay A x (a • y1 + b • y2) = a * pay A x y1 + b * pay A x y2

theorem continuous_pay_left (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    Continuous fun x : Fin m → ℝ => pay A x y

theorem continuous_pay_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) :
    Continuous fun y : Fin n → ℝ => pay A x y

theorem lsc_pay_left (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    LowerSemicontinuousOn (fun x => pay A x y) (mixed m)

theorem usc_pay_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) :
    UpperSemicontinuousOn (fun y => pay A x y) (mixed n)

theorem quasiconvex_pay_left (A : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    QuasiconvexOn ℝ (mixed m) fun x => pay A x y

theorem quasiconcave_pay_right (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) :
    QuasiconcaveOn ℝ (mixed n) fun y => pay A x y

theorem exists_saddle_point_mixed {m n : ℕ} [NeZero m] [NeZero n] (A : Fin m → Fin n → ℝ) :
    ∃ p ∈ mixed m, ∃ q ∈ mixed n,
      IsSaddlePointOn (mixed m) (mixed n) (pay A) p q
```

The headline is `exists_saddle_point_mixed`: for every `m`-by-`n` real payoff matrix
`A`, there exist mixes `p` in `mixed m` and `q` in `mixed n` such that
`IsSaddlePointOn (mixed m) (mixed n) (pay A) p q` — no unilateral deviation helps either
player. `mixed` and `pay` are the simplex and the bilinear expected payoff; the twelve
lemmas between them are the simplex's convexity, nonemptiness and compactness, the
payoff's bilinearity and continuity, and Sion's four analytic obligations
(lower/upper semicontinuity, quasiconvexity, quasiconcavity), which the bilinear payoff
discharges because it is affine in each argument.

Axiom set of all fourteen counted results: `propext, Classical.choice, Quot.sound` — the
ordinary background of mathlib, with nothing economics- or game-theory-specific smuggled
in. No `sorry`; the audit rows are in `docs/ledger.md`.
</details>

## The whole Austrian program, claim by claim

Most arguments about Austrian economics are arguments about a bundle of claims with wildly
different logical strength glued together under one name and treated as if they
were a single claim. So we read the primary sources and wrote down every assertion with
mathematical content in it, one row per claim, and labelled each: **proved here**,
**provable and not yet done**, **true by definition**, **empirical**, **refuted or
dissolved**, or **blocked** because the library we build on cannot express it yet.

That document is [`docs/austrian-map.md`](docs/austrian-map.md). Four of its findings are
worth previewing, since each one is a place where the commonly repeated version of a
claim does not match the source text:

- **The calculation debate has a real theorem in it, and it is not about ownership.** What
  Mises actually gives is an example: two goods that each cost ten hours, one of them using
  more of a material that is scarce, and the verdict that a labour-hour ruler calls them
  equal. We tested whether his claim was the sharp modern one — that a labour ruler ranks
  plans correctly *exactly when* labour is the only binding constraint — and it is not. That
  biconditional is our own formulation, and it is **retired** in this repository
  (`docs/citations.md` §4d), because in his accounting the material factor is binding and
  earns no rent at the same time, so bindingness is not the condition. What is proved instead
  is a condition and a sufficient case: a one-number ruler can decide feasibility exactly when
  it is constant across everything feasibility distinguishes, and a world with no second
  factor is one where it does. We also prove what his example is missing: value the material
  at ρ per unit and P outranks Q exactly when ρ exceeds 1, which is a positive scarcity rent
  and nothing else. The famous conclusion, that private ownership of the means of production
  is therefore required, does not follow from any of this: the rigorous mechanism results in
  the neighbourhood contain no ownership hypothesis at all. And the sentence usually quoted as
  Mises's own version of it was written by an editor in 1990.
- **Prices do not turn out to economize on knowledge, in our own file about prices.** Our
  characterization says which *form* a necessary message must take, and says nothing about
  its *size* — Hayek's claim was about size, and about discovery rather than verification.
  The theorem people keep reaching for to support Hayek does not speak to his sentence.
  Nothing here refutes Hayek; it just declines to launder him through a result he did not
  have.
- **Rothbard's law of demand is a theorem for one unit, and for many units it needs his
  value scale** (result 6 above). We first wrote that the premise he reached for was not the
  one that closes the gap; that was wrong, and it is corrected in `docs/citations.md` §3 (C8).
  Stated properly — a maximum buying price per unit — his premise *does* close the gap
  (`ladder_never_rises`), and our own counterexample is not a value-scale buyer at all
  (`this_buyer_has_no_ladder`). What the file actually shows is that his premise is
  load-bearing, not that it fails.
- **The commodity-versus-fiat question has no formal stability theorem on either side**,
  and the pieces that do exist lean against the commodity standard: multiplicity afflicts
  any medium, and a fiat medium with no storage cost can out-compete a commodity one.
  "Commodity money is stable, fiat is not" is a theorem we expect to come out false, which
  is worth saying before someone spends a month formalizing it.

The document also lists the attribution errors we found in our own reading list, including
seven sentences circulating in the praxeology literature that get zero hits in the books
they are cited from, and the fact that the master-builder simile everyone cites to *The
Theory of Money and Credit* is not in that book at all.

## What is not proved, said plainly

- **Money's emergence is not proved yet.** Only the rules of the Kiyotaki–Wright
  game and the shape of their strategy space are checked. Existence, the parameter
  region where *no* steady-state equilibrium exists, and the belief-driven
  multiplicity in another region are still to come.
- Two formulas in the Kiyotaki–Wright paper were unreadable in the copy we could
  access. Wherever a result eventually depends on them they will appear in the
  code as **named assumptions, visible in the theorem statement**, never as facts.
- **The dimension half of the communication lower bound is not proved.** Result 15
  proves the finite (bit) branch — over a finite message alphabet an efficient protocol in a
  normalized problem carries at least `log|U*|` bits — over distinct per-agent information,
  with the normalization a named hypothesis. The companion statement for an infinite message
  space, a dimension bound, and the exact communication burden for `N > 2` remain open, as
  they are in the publisher's own text. We cite them; we do not claim to have proved them.
- A companion Nisan–Segal result, a `(2^L − 1)` bound, is about geometric
  dimension rather than bits. We **cite** it; we do not claim to have proved it.
- **Nothing here says markets beat planning, or that any real institution behaves
  like these models.** Every model in this repository presupposes a known set of
  feasible allocations, a common standard of value with free side-transfers, and
  common knowledge of what is possible. The results concern what any decision
  procedure must *communicate*, given those assumptions. Each source file says so
  at the top.
- **The one claim we took back.** We once sketched an argument that debt growing
  faster than income faster than is sustainable must eventually fail to roll over.
  The algebra worked; the economics did not. The model gave its borrower an outside
  option no sovereign in a closed system has — paying off in full at the terminal
  date without consequence — so the "crash" was a boundary condition we invented,
  not a conclusion. We de-asserted the headline, kept the arithmetic, and
  quarantined the file with a banner saying exactly that. The *sound* nearby
  theorem is different and we state that instead: an **open** economy, where a
  foreign lender genuinely can refuse, has a maximum sustainable debt-to-GDP growth
  rate `(1+r)/(1+g)`, and exceeding it exhausts that lender's tolerance. That is a
  balance-of-payments argument, not a fiscal-sustainability argument.

## Two honesty rules, enforced by machinery

**The formula you cannot open, you do not assert.** Some of our sources reach us
only as third-party copies with unreliable mathematics. Any theorem that would
need one of those formulas carries it as a *named hypothesis* in the statement, so
the dependency is visible in the type, and it is listed as unverified in
[`docs/ledger.md`](docs/ledger.md). Discharging one requires a commit that says so.

**A citation is a claim about a document, and we log who checked it.**
[`docs/citations.md`](docs/citations.md) records, for every source, whether we
opened the primary text or are relying on a secondary account. Four citations in
this project's history turned out to be things we had assumed rather than read; all
four are still in that file, marked retracted, with the evidence that killed them. A
fifth was caught before it could do any damage: the bricks analogy is standardly cited
to Mises's *The Theory of Money and Credit*, so we downloaded that book, extracted its
text, and counted — the word "brick" appears zero times, and "builder" zero times. The
simile is real, but it is in *Human Action*, three decades later. Counting words in a
book is the same instinct as checking a proof by machine, and it is cheap.

## What we are working on next

What has changed since this section was first written: the first item used to be
prospective and is now partly proved, so it is stated as a result plus a remainder.

**The cost of prices, in bits.** Result 3 says price-carrying messages are necessary. The
follow-up — how many bits they need — is now result 15: the generalization to genuinely
different per-agent information is encoded, and the finite (bit) branch of the lower bound is
proved. The remainder is the infinite-message dimension branch, which stays open.

**The Austrian capital and money program, which is now partly proved.** Result 5
formalizes the feasibility-and-selection core of the master-builder passage: below a
computed threshold, cheap money ranks the unfinishable blueprint above the finishable one.
The companion observation — that a builder allowed to choose only among finishable projects
is safe whatever the rate does — is true by construction, and we label it housekeeping
rather than counting it as a result. Result 6 pins the law of demand: proved for a single
unit from one behavioural axiom, and false as soon as a buyer may buy two, with the
counterexample checked exhaustively. The rest of the program is
inventoried claim by claim in [`docs/austrian-map.md`](docs/austrian-map.md) — Böhm-Bawerk's
no-arbitrage term structure, Wieser's imputation
system (both halves now proved: the double-counting defect in section 12, the simultaneous system and
its determinacy in section 14), the fractional-reserve pigeonhole argument with its
contract premise made a named hypothesis — and each is read from a primary text before any
of it is encoded. Nothing in that list is claimed here until it has a file and a ledger row.

Here is the claim in its author's own words. Mises is answering the
charge that his theory is an "overinvestment" theory (*Human Action*, 1949, ch. XX §6):

> The whole entrepreneurial class is, as it were, in the position of a master-builder
> whose task it is to erect a building out of a limited supply of building materials.
> If this man overestimates the quantity of the available supply, he drafts a plan for
> the execution of which the means at his disposal are not sufficient. He oversizes the
> groundwork and the foundations and only discovers later in the progress of the
> construction that he lacks the material needed for the completion of the structure.
> It is obvious that our master-builder's fault was not overinvestment, but an
> inappropriate employment of the means at his disposal.

That is not a sentence about the price level. Taken literally it is a sentence about a
plan written against a stock of physical inputs that does not exist: the blueprint is
*physically unattainable*, and the damage shows up as unfinished structure rather than
as rising brick prices. So the formalizable content is a feasibility claim about a
multi-stage production structure under a distorted interest rate — a different object
from the quantity theory, and a different object again from the Kiyotaki-Wright
matching game above. The skeleton we are chasing: a credit injection that raises
money-claims without raising goods, a production structure whose completion requires
those goods, and a proof of what is lost when the shortfall is discovered late instead
of early.

Three attribution findings, because the story is normally told wrong. The simile is
**Mises's own, in *Human Action*** — not Rothbard's. The familiar "bricks, wood, glass,
shingles" enumeration is **Robert P. Murphy's** expansion of it
(*Understanding Money Mechanics*, 2021, ch. 8). And the analogy is **not in *The
Theory of Money and Credit* at all**, though that is the citation people give: we
downloaded the text and counted, and "brick" and "builder" each occur exactly zero
times. Checking a citation by counting words in the document is the same instinct that
made us check a theorem by machine, and it has now caught four references in this
project that were assumed rather than read.

What is claimed above is claimed because it has a file and a ledger row; the rest of
the program, claim by claim in the map above, is not claimed here until it has one.
The primary-source reading is still underway; whatever comes back, including results
that *refute* the Austrian position, gets a file, a row in the ledger, and a
plain-language section here before it is claimed anywhere.

## The tools we chose not to build

We planned to build Perron-Frobenius theory from scratch (the theorem that a
productive input-output matrix has a well-defined maximum growth rate — the thing
you need for multi-stage production models), because sixteen separate pull requests
supplying it to Lean have been sitting unmerged for over a year. We stopped. An
unmerged library is not a publication, and the bit-counting branch of the main
theorem was both more interesting and reachable. We kept the careful analysis of
*why* those pull requests are stuck, since whoever merges them eventually needs it,
and we recorded the decision so nobody here re-litigates it.

## Check it yourself rather than trusting us

Nothing requires trusting this README, or us, or even our checking script. Correctness
is decided by the proof assistant.

```bash
lake build          # builds everything; fails if any proof is broken
./scripts/check.sh  # the audits
```

Toolchain and libraries are pinned in `lean-toolchain` and `lake-manifest.json`, so
what you build is what we built.

`lake build` type-checks every theorem. `./scripts/check.sh` adds five audits per
file: no placeholder proofs (`sorry`) in any spelling; no result depending on a
placeholder; no axiom outside the three allowed ones; every stated theorem
actually audited; no new axioms declared anywhere.

The last two rules earned their keep. One run told us our own theorem-counting
regex could not see a declaration whose first binder was a typeclass argument — it
silently missed three theorems, while reporting the file as audited and green. That
is the exact failure mode a gate exists to prevent, and it was the gate's own bug.

The gate also tests *itself*. Every run plants six fake failures — a placeholder
proof here, a smuggled-in axiom there, a theorem with no audit line there — and
goes red if any fake failure slips through:

| planted defect | gate answer |
|---|---|
| `theorem Gap1 := sorry` | `FAIL R3 … sorryAx` and `FAIL R2 … depends on sorryAx` |
| a smuggled axiom declaration | `FAIL R3 … axiom outside the allowed set: HiddenProbe.badAxiom` |
| a theorem with no audit row | `FAIL R4 … N declarations but M '#print axioms' lines` |

It also plants two genuinely clean files and goes red if *either* gets rejected,
because a detector that fails everything is as useless as one that passes
everything. Twice now this self-test caught a bug in the gate rather than in the
mathematics, including the day it flagged our two best-behaved results for using
*too few* axioms (depending on less than allowed is the good case; the rule now
says so). Both fixes are in the history, with the reasoning.

`docs/ledger.md` lists every theorem, what it assumes, and which logical building
blocks it uses.

The gate's own control file is counted in the headline number too, so here it
is, same disclosure as every result section.

<details>
<summary><b>Exact statement and axioms (3 results)</b></summary>

File: [`Verified/Check.lean`](Verified/Check.lean). These three are throwaway true propositions whose job is to be accepted by the audit -- that is what shows the detectors discriminate
instead of always failing. They are about arithmetic and a 2x2 matrix, not about
the economy, and they are counted in the headline number because they are
machine-checked results like every other entry.

Every declaration the file makes is listed below -- its signature as the file states it, with `@`-attribute lines and proof bodies dropped, as they are in every fold-out here.

```lean
theorem sq_add_ge_four_mul (a b : ℝ) : (a + b) ^ 2 ≥ 4 * a * b

theorem gauss_sum (n : ℕ) : 2 * ∑ k ∈ Finset.range (n + 1), k = n * (n + 1)

theorem two_dim_cs (a b c d : ℝ) :
    (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)
```
</details>

## Our mistakes, left in on purpose

The full commit history is public and unsquashed, and the citation ledger keeps its
corrections visible instead of editing them out. Three citations this project
initially asserted were wrong or invented outright: a fabricated paper title, a
claim that another repository contained a file that does not exist, and a reference
to a chapter by an economist whose name appears zero times in the source it was
cited from. Each is a permanent correction row with the evidence that killed it.

We keep them visible so that a reader can check the corrections along with
the results.

## Layout

| Path | What's in it |
|---|---|
| `Econ/Ricardo.lean` | comparative advantage, numeraire-free |
| `Econ/Reswitching.lean` | reswitching; no aggregate capital quantity permitted |
| `Econ/Prices.lean` | Nisan–Segal Proposition 1: the message ↔ price characterization, both directions, plus the non-vacuity witness |
| `Econ/PriceBits.lean` | Nisan–Segal Proposition 2, bit branch: the message-space lower bound behind result 3, over distinct per-agent type spaces, with the normalization carried as a named hypothesis |
| `Econ/Medium.lean` | Kiyotaki–Wright 1989, part 1: strategy space, what a medium is, barter's failure |
| `Econ/Structure.lean` | the bricks theorem: cheap money selects the blueprint the savings cannot finish |
| `Econ/Demand.lean` | the law of demand: proved for one unit from almost nothing, false for two units with an explicit table |
| `Econ/Pipeline.lean` | Hayek's maximum fall-off rate: when a one-period test for "saving is falling too fast" reads the true threshold, and the budget slack that makes it misfire |
| `Econ/Calculation.lean` | Mises's P and Q: one scalar score cannot decide executability while a second thing is scarce, the fibre-constancy condition under which it can, and the scarcity rent his example turns out to need |
| `Econ/LossImputation.lean` | Wieser against Menger: reckoning each complementary element by its own loss counts the shared surplus n − 1 times over, exactly when that is right, and what changes when a broken combination keeps some of its return |
| `Econ/MarginalValue.lean` | Menger's marginal law: a unit of a stock is worth its least important use, computed on his four example quantities, and the selection rule is proved invariant under every re-labelling of importance |
| `Econ/Processes.lean` | what a capital structure is here: several dated processes against one fund, the two fall-off counterexamples rebuilt as sums of processes, and the fact that only a starting process can make total need rise |
| `Econ/ImputationSystem.lean` | Wieser's simultaneous imputation: his three equations and his answer, checked; the non-zero determinant that makes the answer unique; and the one-equation case where the accounts close and nothing is determined |
| `Econ/Shape.lean` | malinvestment is not overinvestment: equal total outlays, one completable plan and one not, plus the proof that a total-only feasibility test cannot tell them apart |
| `Econ/Aggregate.lean` | the arithmetic behind "the impossibility is in the sum": jointly impossible plans, each individually sound, plus the rule that would prevent it and what that rule costs |
| `Econ/Minimax.lean` | von Neumann's minimax theorem for finite zero-sum games, via Sion: the mixed-strategy saddle point that foundations the game-theoretic content (the Kiyotaki–Wright money work) |
| `Verified/Check.lean` (3) | three throwaway true propositions whose job is to prove the audit works |
| [`CONTRIBUTING.md`](CONTRIBUTING.md) | how to contribute: the six-step loop, the honesty rules, the six status labels |
| `docs/ledger.md` | per-theorem ledger of assumptions and axioms |
| [`docs/austrian-map.md`](docs/austrian-map.md) | **every Austrian claim we could find, one per row, labelled proved / provable / identity / empirical / refuted / blocked** |
| `docs/citations.md` | provenance ledger, corrections and retractions kept |
| `scripts/check.sh` | the self-testing gate |
| `scripts/` | the exact-rational root-count kernel and its 20 self-checks (`test_sturm.py`), plus `precheck_b.py`, an earlier circulating-capital search for a reswitching pair, kept with its notes on why that route needs Perron-Frobenius machinery we do not have |
| `.hermes/plans/` | the research plan, including results we decided *not* to chase |
| `drafts/` | **unfinished and unendorsed.** Includes quarantined claims we believe to be false, labelled as such in the files. Not in the build, not in the claims above |

## License and citing

Apache 2.0, see `LICENSE`. The full commit history is public, including the
corrections, so the provenance claims above can be checked rather than read.

Cite the individual theorem statement and the commit you read. If you find a
statement in this repository that misdescribes its source, that is a bug and we
want it as an issue, not a correction in a footnote.
