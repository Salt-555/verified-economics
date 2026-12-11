# Declaration ledger

Axiom data below was transcribed by hand from the `#print axioms` output of
`bash scripts/check.sh` (Lean 4.36.0, mathlib v4.36.0). The first pass on 2026-12-02
covered `Econ/Ricardo.lean`, `Econ/Reswitching.lean` and `Verified/Check.lean`, plus
one direct `lake env lean Econ/Prices.lean` run for the Nisan–Segal section; later
sections were added as the corpus grew, from later runs of the same check. The script
prints the raw lines; it does not write this file, and this table is not regenerated
automatically, so if the two ever disagree, trust the script. Declaration counts per
file are checked against the audit lines by gate rule R4, so a theorem with no audit
row fails the build.

**Every declaration below rests on at most Lean's standard three axioms**
`[propext, Classical.choice, Quot.sound]` — an upper bound enforced by gate rule R3
(a subset test), never an expected value. Most report all three, but the corpus is
deliberately more constructive than that in places, and the rows below say so:
`Medium.trades_symmetric` and `Medium.barter_is_not_a_medium` depend on **no axioms
at all**, and several `Demand` and `Econ.Calculation` results rest on `[propext]` or
`[propext, Quot.sound]` alone. No corpus declaration rests on `sorryAx`, so none
rests on an unchecked step.

| Declaration | What it needs | Reads as |
|---|---|---|
| `Ricardo.labourSaving` | positivity of the four unit labour requirements; `h_ca : a₁C·a₂W < a₂C·a₁W`; `δ > 0` | the reallocation: cloth output exactly unchanged, wine output strictly up |
| `Ricardo.england_bundle_unattainable` | `0 < a₁W`; `x > 0`; `a₁C / a₁W < t` | England's traded bundle is unattainable at home |
| `Ricardo.portugal_bundle_unattainable` | `0 < a₂W`; `z > 0`; `t < a₂C / a₂W` | Portugal's traded bundle is unattainable at home |
| `Ricardo.interval_nonempty` | `0 < a₁W`; `0 < a₂W`; `h_ca` | comparative advantage *is* the nonemptiness of the mutual-gain interval |
| `Ricardo.mutualUnattainability` | both side results' hypotheses | terms of trade inside the interval ⟹ neither traded bundle is producible at home (NOT a welfare claim: no preferences in this file) |
| `Ricardo.ricardo_ca` | none | 100·80 < 90·120, Ricardo's table satisfies `h_ca` |
| `Ricardo.ricardo_one_for_one_inside` | none | 5/6 < 1 < 9/8: the 1-for-1 exchange is inside the interval |
| `Ricardo.ricardo_traded_bundles_unattainable` | `x > 0`; `z > 0` | the chapter's conclusion on the 1817 coefficients |
| `Ricardo.ricardo_reallocation` | none | 10 man-years England + 9 Portugal: cloth unchanged, wine up 7/240 |
| `Ricardo.reversed_tech_trade_attainable` | `0 ≤ x` | control: reverse England's technology and the same trade is attainable at home |
| `Ricardo.reversed_tech_ratio_fails` | none | control: the strict-gain premise genuinely fails there |

## What the ledger is asserting about hypotheses

- `h_ca` is the only economic hypothesis in the production-side results. Strip
  it and `labourSaving` and `interval_nonempty` have nothing to prove from.
- `x ≤ Q` (do not export more cloth than you hold) is **not** a premise of
  `england_bundle_unattainable`. It is a modelling constraint on admissible trades, and
  the inequality never consults it. Recorded so nobody later mistakes the
  omission for an oversight.
- No preference, utility, welfare, or equilibrium concept appears anywhere in
  `Econ/Ricardo.lean`. These are accounting identities about labour
  requirements, which is the level on which ch. VII actually argues.
- Terms of trade `t` are units of wine per unit of cloth, positive by being
  compared to positive autarky ratios in the hypotheses that use them.

## Source

Ricardo, *On the Principles of Political Economy and Taxation* (1817), ch. VII.
Coefficients 100/120 (England, cloth/wine) and 90/80 (Portugal, cloth/wine) are
the text's own numbers, in the two sentences quoted in `Econ/Ricardo.lean`.

---

# Reswitching declarations

`Econ/Reswitching.lean`. Same axiom set for all fourteen:
`[propext, Classical.choice, Quot.sound]`, no `sorryAx`.

| Declaration | What it needs | Reads as |
|---|---|---|
| `costDiff_factorises` | none | unit-cost difference is `-R((R-2)(R-3))`, exact |
| `switch_points_independent_of_wage` | `0 < w` | **Demoted 2026-12-02.** `w * a < w * b ↔ a < b`: a fact about ordering in ℝ (`mul_lt_mul_of_pos_left`). The model contains no wage variable, so it cannot be evidence about wage normalization; the economic content is in `unitCost`, not here. Kept as a remark, not carried as a result. |
| `A_cheaper_at_zero_interest` | none | at `R = 1` cost is embodied labour: 10 < 12 |
| `A_cheaper_below_first_switch` | `1 ≤ R`, `R < 2` | A cost-minimising below the first switch |
| `B_cheaper_between_switches` | `2 < R`, `R < 3` | B cost-minimising between the switches |
| `A_cheaper_above_second_switch` | `3 < R` | A cost-minimising again above the second switch |
| `reswitching` | none | A at `R = 3/2`, B at `R = 5/2`, A at `R = 4` |
| `switch_iff` | `1 ≤ R` | the switch points are exactly 2 and 3, no others |
| `quad_not_three_roots` | not all three coefficients zero | a non-zero quadratic has at most two roots |
| `at_most_two_switch_points` | the two methods differ; `0 < R₁,R₂,R₃` | **Status corrected 2026-12-02.** The degree of a polynomial. Fratini's own sentence contains the proof; this makes the hypotheses explicit for arbitrary coefficients. Housekeeping, not a contribution. |
| `duration_first_switch` | none | `Θ_A = 21/10 > 2 = Θ_B` at `R = 2` |
| `duration_second_switch` | none | `Θ_A = 71/32 < 37/16 = Θ_B` at `R = 3` |
| `affine_one_crossing_only` | `r₁ < r₂ < r₃` | an affine function cannot be negative at both ends and positive between |
| `no_reswitching_under_simple_interest` | three strict cost inequalities | the same coefficients cannot reswitch under simple interest |

`quad_not_three_roots` is not `private` on purpose: a `private theorem` inside a
`namespace` elaborates to a `_private.Econ.Reswitching.N` name, which makes the
`#print axioms` ledger unreadable.

## What this ledger is asserting about hypotheses

- `unitCost` is one commodity's unit cost with wages advanced and compounded;
  there are no inter-industry inputs. That is why no Perron-Frobenius or
  price-positivity hypothesis appears: `R ≥ 1` is the only side condition used.
- `switch_iff` needs `1 ≤ R` genuinely, not decoratively. Drop it and `R = 0` is
  a third solution of `pA R = pB R` (the cost difference is `-R(R-2)(R-3)`, so
  the cubic has a root at the origin that is not a switch point in any economic
  sense). The hypothesis is exactly what makes the switch set `{2, 3}`.
- `A_cheaper_below_first_switch` and `B_cheaper_between_switches` also consult
  `1 ≤ R` (only to get `0 < R`); `A_cheaper_above_second_switch` needs no
  domain hypothesis at all, since `3 < R` already implies `0 < R`.
- `affine_one_crossing_only` and `no_reswitching_under_simple_interest` carry no
  nonnegativity hypothesis on the rates. The non-reswitching result under simple
  interest is global over `ℝ`, which is the structural contrast with the
  compound-interest exhibit.
- `duration` is marked `noncomputable` because it divides in `ℝ`; that is a
  universe fact about `Real`, not a gap in the argument.
- No utility, welfare, demand, or equilibrium concept appears. Technique choice
  here means literally "lower unit cost at the given interest factor", which is
  the source's own phrasing ("cost-minimising method").
- `at_most_two_switch_points` is stated for positive interest factors only, since
  the common factor `R` is cancelled from the comparison. It needs the two methods
  to differ: identical methods have equal cost at every rate.
- What this file does **not** prove, so nobody reads more into it than the kernel
  grants: the *neighbourhood* form of the `Θ` ordering (the two `duration_*` rows
  are point-values at `R = 2` and `R = 3`; the source asserts an open-interval
  ordering), the paper's net-output-per-worker paradox (his eqs. (12)-(13), prop.
  3), and anything requiring produced means of production — no wage-profit
  frontier, no aggregate capital reversing. The two `duration_*` rows and the
  `Θ` definition are also the only places where the paper's notation `Θ` is
  interpreted at all.
- The definition of reswitching quoted in the module docstring quantifies over
  pairs `(r, w)` and says "most profitable". Everything proved here is at a fixed
  wage and says "lower unit cost". That is the source's operative criterion, and
  `switch_points_independent_of_wage` shows the wage choice cannot hide a switch
  in this model, but the two statements are not the same statement.

## Source

Fratini, *A note on re-switching and the neo-Austrian concept of the average
period of production*, MPRA Paper 87306 (June 2018), eqs. (3), (5), (11), §4,
footnote 6. Open access, opened 2026-12-02. The coefficients (2,7,1) and (8,2,2)
are his footnote 6; he attributes similar examples to Samuelson (1966, p. 569)
and Harcourt (1972, pp. 151-52), neither of which was opened here.

---

# Nisan–Segal declarations (`Econ/Prices.lean`)

Transcribed 2026-12-03 from `lake env lean Econ/Prices.lean`. The previous
snapshot of this section (2026-12-02) recorded one proved declaration and a
stated-not-proved target; that target is now a theorem. Twelve proved
declarations, every one on `[propext, Classical.choice, Quot.sound]`, no
`sorryAx` anywhere. Statements quoted verbatim with page numbers in
`docs/citations.md` §2. Adversarial review wave #2 (`deleg_159aeaec`) verdict:
math SOUND, no vacuity, no circularity; the divergences it found were in what we
*claim* rather than what we prove, and are recorded below and in the file.

| Declaration | What it needs | Reads as |
|---|---|---|
| `Prices.prop1` | `[Fintype N]`, `[Fintype V]`, `valuation : V → K → ℝ`, and `hex : hasExistence P` (their standing Existence; the proof does not consume it — it fixes which protocols the statement is about) | **Proposition 1, both directions, finite type spaces.** A protocol realizes the efficient allocation rule **iff** there is an assignment of prices to its messages that makes it a price-equilibrium protocol. The paper's headline characterization |
| `Prices.prop1_onlyIf` | `hreal`: the announced allocation is efficient at every accepting profile — i.e. the left side, nothing else | the "only if" direction: the paper's own prices `pᵢₖ = sup_{vᵢ ∈ Λᵢ⁻¹(m)} (uᵢk − uᵢk̂)` satisfy their (1) and (2) |
| `Prices.prop1_if` | the price-equilibrium property alone | the "if" direction: First Welfare applied message by message; says nothing about the message space |
| `Prices.firstWelfare_of_priceEquilibrium` | `h1` = their eq. (1) for all agents and all allocations; `h2` = their eq. (2); no finiteness on `K` | the state-level lemma behind `prop1_if`. Proof is their own sentence — add the `N` inequalities of (1) and (2), cancel the prices |
| `Prices.messagePrices_individual_optimal` | only that a supremum bounds its own set, plus the playing type lying in his own fibre. **No efficiency hypothesis** | obligation (1) — their "by construction (1) holds" |
| `Prices.messagePrices_announced_eq_zero` | one fibre witness | `pᵢₖ̂ = 0`: the quantity being maximized is `uᵢk̂ − uᵢk̂` at the announced allocation, so this is the identity that turns obligation (2) into `Σᵢ pᵢₖ ≤ 0` |
| `Prices.messagePrices_attained` | `[Fintype V]` | on a finite type space the sup is attained, so each agent individually has a maximizing type |
| `Prices.sum_messagePrices_le_zero` | efficiency at one assembled profile; `Classical.choice` for the per-agent picks | obligation (2): `Σᵢ pᵢₖ ≤ 0 = Σᵢ pᵢₖ̂`. The two steps carrying content are attainment of each fibre supremum and efficiency at the assembled profile; the product structure of a fibre (their Privacy Preservation) is what makes assembling the profile legal, and in this encoding it is definitional, so no line of the proof consumes it |
| `Prices.fibre_finite` | `[Fintype V]` | bookkeeping: the set being supervised is finite, which is what buys boundedness without any hypothesis on values |
| `Prices.directRevelation_hasExistence`, `Prices.directRevelation_realizes` | `[Fintype K]`, `[Nonempty K]`; notably **not** `[Fintype V]` (the linter says so, and it is a fact, not an accident) | **the class is inhabited.** Direct revelation — messages are full declarations `N → V`, agent `i` accepts exactly the declarations reporting his own type, the designer announces a surplus-maximizing declaration — satisfies Existence and satisfies the left side of Proposition 1. A characterization of an empty class would be worth nothing |
| `Prices.exists_prices_directRevelation` | the above, via `prop1` | Proposition 1 instantiated: supporting prices *exist* for direct revelation, and by the proof they are the extracted `messagePrices` |
| defs: `Prices.Efficient`, `PriceEquilibrium`, `Protocol`, `profile`, `accepted`, `hasExistence`, `realizesEfficient`, `fibre`, `netValue`, `netValueAt`, `messagePrices`, `efficientOutcome`, `directRevelation` | definitions, not theorems | §2.1 `F*`, Definition 2 (p. 199), Definition 1 (p. 197): `Protocol` carries only `accept` and `outcome`, so **Privacy Preservation holds by construction and is not a field either**; Existence is the separate def `hasExistence`, supplied as `prop1`'s `hex`. Plus the fibre `Λᵢ⁻¹(m)`, `Λ(u)`, "realizes", the §3 price construction, and the direct-revelation witness |

### Divergences from their statement that we disclose rather than fix

1. **One type space for all agents.** They allow `U = U₁ × ⋯ × U_N` with distinct
   `Uᵢ`; `Protocol` takes one `V` and one `valuation`, forcing `U₁ = ⋯ = U_N`.
   Proposition 1 is indifferent, but their Corollary 1 ("for each `u₁ ∈ U₁` there
   is a dual `u₂ ∈ U₂`") cannot be stated in the present structure. Generalizing
   to `V : N → Type` is task 2.0 of the counting phase.
2. **`[Fintype V]` is stronger than the proofs need.** Review wave #2 recompiled
   `messagePrices_announced_eq_zero` with no `[Fintype V]` at all, and the whole
   revenue obligation with only per-fibre finiteness
   (`/home/salt/.hermes/cache/scratch/prices-review/Weakened.lean`).
   `messagePrices_attained` is the single genuinely finitary step. Their §3
   requires neither, working with suprema over product rectangles; we keep
   `Fintype V` because Lean's `sSup` of a set unbounded above is `0`, which would
   silently misprice.
3. **There are valuation classes where the equivalence is tautological** — e.g.
   every type indifferent over allocations, where the extracted prices are
   provably `0` for every protocol and both sides hold for every protocol
   (`/home/salt/.hermes/cache/scratch/prices-review/Degenerate.lean`). The
   theorem's content is uniform over classes, not at every instance; say so in
   the paper rather than let a reader find it.
4. `p` is curried as `M → N → K → ℝ` where they write `M → ℝ^{NK}` (same object);
   `N ≥ 2`, which they assume to avoid the trivial case, is not imposed.

Two corrections to the 2026-12-02 row for the old `Prices.prop1OnlyIf`:

1. The "hypothesis their prose omits" was an artifact of my own too-wide
   encoding, not a gap in their argument. The draft indexed acceptance directly
   by valuations `N → K → ℝ`; the faithful encoding indexes by the type space `V`
   with `valuation : V → K → ℝ`, which is exactly their `Λᵢ : Uᵢ ⇒ M`. With that
   fix no extra hypothesis is needed and none was added.
2. The "rectangle step" (`Σᵢ sSup = sSup Σᵢ`) never needed a lattice API. On a
   finite fibre the suprema are attained, so the maximizers can be assembled
   into a profile and the inequality is their efficiency hypothesis at that
   profile — the finite case of the same move their product-rectangle argument
   makes in general. `accepted` and `hasExistence` also lost an unused
   `valuation` argument: acceptance depends on types, not values, which is
   precisely why the fibre is a product.

---

# Communication-lower-bound declarations (`Econ/PriceBits.lean`)

Transcribed 2026-12-10 from `lake env lean Econ/PriceBits.lean`. Eleven proved
declarations, every one on `[propext, Classical.choice, Quot.sound]`, no `sorryAx`
anywhere. This is Nisan–Segal §4 (pp. 202–204): the heterogeneous generalization that
divergence 1 of the `Prices.lean` section above logged as "task 2.0 of the counting
phase", plus Lemma 1 and Proposition 2's bit branch. The quantitative Definition 3 (a
sup-norm inequality) is a ⚠ reconstruction in `docs/citations.md` and is NOT encoded;
its prose consequence is the named hypothesis `NormalizedStates`, which appears in the
statement of every §4 theorem that consumes it. Statements are quoted with page numbers
in `docs/citations.md` §2 and the file header.

| Declaration | What it needs | Reads as |
|---|---|---|
| `PriceBits.fibre_finite` | per-agent `[Fintype (V i)]` | bookkeeping: the set the price supremum supervises is finite, which is what buys boundedness without any hypothesis on values |
| `PriceBits.messagePrices_announced_eq_zero` | one fibre witness | `pᵢₖ̂ = 0`, heterogeneous: the quantity being maximized is `uᵢk̂ − uᵢk̂` at the announced allocation |
| `PriceBits.messagePrices_individual_optimal` | only that a supremum bounds its own set, plus the playing type lying in his own fibre. **No efficiency hypothesis** | obligation (1) — their "by construction (1) holds" |
| `PriceBits.messagePrices_attained` | `[∀ i, Fintype (V i)]` | on a finite type space each agent's fibre supremum is attained |
| `PriceBits.sum_messagePrices_le_zero` | efficiency at one assembled profile; `Classical.choice` for the per-agent picks | obligation (2): `Σᵢ pᵢₖ ≤ 0`; Privacy Preservation is definitional here (acceptance is indexed by one agent's own type), so no line consumes it |
| `PriceBits.prop1_onlyIf` | `hreal`: the announced allocation is efficient at every accepting profile | Proposition 1, "only if" direction, over DISTINCT per-agent type spaces — the `Prices.lean` theorem with divergence 1 repaired |
| `PriceBits.eq_of_le_of_sum_eq` | termwise `≤` plus equal sums | a termwise inequality of real functions whose sums are equal is termwise equality |
| `PriceBits.netPrice_const` | `s ∈ star` (constant surplus) and a price equilibrium at `s` | Lemma 1's key step: at a state of `U*`, `k ↦ uᵢk − pᵢk` is constant in `k` |
| `PriceBits.lemma1` | `NormalizedStates`, both states in `star`, `u ≠ u'` | Lemma 1 (p. 203): distinct states of `U*` have disjoint price-equilibrium sets — the fooling set |
| `PriceBits.prop2_injective_selection` | `NormalizedStates`, `hasExistence`, `hreal` | Proposition 2's first statement: the message correspondence restricted to `U*` has an injective selection |
| `PriceBits.prop2_card_bound` | `[Fintype M]`, plus the above | Proposition 2, cardinality form (p. 203): `|U*| ≤ |M|`; read information-theoretically, at least `log|U*|` bits. The dimension branch is NOT claimed |
| defs: `PriceBits.Efficient`, `PriceEquilibrium`, `HProtocol`, `profile`, `accepted`, `hasExistence`, `fibre`, `netValue`, `netValueAt`, `messagePrices`, `NormalizedStates`, `star` | definitions, not theorems | §2.1 `F*`, Definition 2, the heterogeneous Definition 1 (`HProtocol` carries only `accept` and `outcome`, so Privacy Preservation holds by construction), the §3 price construction, and the §4 objects: the named normalization hypothesis and the fooling set `U*` |

---

# Kiyotaki–Wright declarations (`Econ/Medium.lean`)

Source: Kiyotaki & Wright (1989), "On Money as a Medium of Exchange", *JPE*
97(4):927–954, DOI 10.1086/261634 — read from a third-party copy of the JSTOR
pages; formulas ⚠-flagged in `docs/citations.md` §4 are quarantined as explicit
hypotheses in later parts and none of them appears here. Indexes `0,1,2` stand
for the paper's `1,2,3`. Part 1 only: environment, `τ`, the trade rule, the
medium-of-exchange definition, and the two facts that need no value functions.

| Declaration | What it needs | Reads as |
|---|---|---|
| `Medium.models_are_distinct_and_nobody_is_self_sufficient` | none beyond `[propext, Quot.sound]`; proved by `decide` | Model A (`i* = i+1`) and Model B (`i* = i−1`) really are different economies, and in neither does anybody produce what he consumes — the combinatorial reason trade is needed at all |
| `Medium.trades_symmetric` | **no axioms at all** | their trade rule `τᵢ(j,k)·τ_h(k,j) = 1` is the same event from either side of a pairwise meeting. Constructive: no Choice, no Quotient soundness |
| `Medium.card_holdable` | `fin_cases` over `Fin 3` + `decide`; axioms `[propext, Classical.choice, Quot.sound]` | each type faces exactly two holdable goods: everything but the one he consumes |
| `Medium.eight_ways` | `decide`; same axiom set | **their enumeration, computed.** "there are exactly eight ways to choose `max(V₁₂,V₁₃)`, `max(V₂₁,V₂₃)`, and `max(V₃₁,V₃₂)`" — the object is `(i : Fin 3) →` a choice from a 2-element set, so the case analysis they cap at eight has exactly eight cases |
| `Medium.barter_is_not_a_medium` | **no axioms at all** | a regime in which each type accepts only his own consumption good contains no medium of exchange. Purely from their definition; no payoffs, no meeting probabilities |
| `Medium.modelAFundamental_has_a_medium` | `decide` | the Model A fundamental pattern (type II accepts good 1 while consuming good 2) does contain a medium, and it is the good they name. A witness to the definition, **not yet a verified equilibrium** |

Defs: `Good`, `prodA`, `prodB`, `Tau`, `trades`, `holdable`, `ReducedProfile`,
`isMedium`, `barter`, `modelAFundamental`. `isMedium τ m := ∃ i j, m ≠ i ∧ τ i j m
= true` — their §I definition, with the "not used in production" clause discharged
by the model having no produced inputs, which is recorded in the docstring rather
than slipped past.

# The bricks declarations (`Econ/Structure.lean`)

Mises, *Human Action* ch. XX §6 (see `docs/citations.md` for the primary-source row and
the finding that the analogy is absent from *The Theory of Money and Credit*). Model:
one physical input good, savings `S = 1`, two dated processes — `A` = one stage, cost 1,
payoff 1; `B` = two stages, cost 1 at each, payoff 3.

| Declaration | Needs | Reads as |
|---|---|---|
| `A_feasible` | none | `(1 : ℝ) ≤ 1` — process `A` fits the one unit of savings. Stated so the two halves of the example sit in the same file and the reader cannot silently compare an affordable process with an unaffordable one without noticing |
| `B_infeasible` | none | `¬ (1 + 1 ≤ 1)` — process `B`'s two dated unit costs exceed the stock. The shortfall is one unit of a physical good; no money variable appears anywhere in this file |
| `pv2_unit_cost` | `R ≠ 0` | `pv2 V 1 1 R = (V - 1 - R) / R²`. The closed form the pre-Lean search (`drafts/bricks_rate.py`) found numerically over 9,797 rational-rate comparisons, proved rather than sampled |
| `pvA_zero` | none | `pvA R = 0` for **every** `R`: cost and payoff fall in the same stage, so the affordable process is invisible to the interest rate. This is why a rate distortion can re-rank the menu without touching what is affordable |
| `pvB_closed_form` | `R ≠ 0` | `pvB R = (2 - R) / R²` — the bricks curve: positive below 2, zero at 2, negative above |
| `select_infeasible_below` | `1 ≤ R < 2` | `pvA R < pvB R`. **Cheap money selects the blueprint the savings cannot finish.** The whole mechanism in one inequality, over the entire interval below the threshold, not at one plotted rate |
| `crossing_unique` | `0 < R` | `pvB R = pvA R ↔ R = 2`. The threshold exists and is the only crossing, so the interval in the row above is a genuine region and not an artifact of two curves touching |
| `feasible_menu_is_safe` | `Fintype P`, `DecidablePred feasible`, one feasible process exists | a maximizer of *any* objective over the feasible subset is feasible. **The rate is not the injury.** A low interest rate cannot produce a bust when the chooser is confined to processes the savings can complete; what makes the bust possible is that credit lets him start one |
| `sunk_monotone` | `0 ≤ costs n`, `d₁ ≤ d₂` | prefix sums of consumed inputs are monotone in the discovery stage. Mises's builder halts the site the moment he learns the count; this is the sense in which that moment is not neutral |
| `pv_ranking_iff_below_threshold` | `0 < R` | `pvA R < pvB R ↔ R < 2`. Sharpens `select_infeasible_below`, which was proved only on `1 ≤ R < 2`: over the whole positive range the ranking is equivalent to being below the threshold, so there is no low-rate interval where the safe blueprint wins |
| `sunk_strict` | `0 ≤ costs n`, `d₁ < d₂`, and some stage in `[d₁, d₂)` burns a positive amount | the inequality is strict. **This is the version with content**; `sunk_monotone` above is true of the identically zero sequence and therefore about nobody's decision |
| `credit_enlarges_menu_iff_shortfall_exists` | `0 < L` | with savings `S` and credit line `L`, some blueprint is nominally admissible and goods-infeasible, and every goods-feasible blueprint stays nominally admissible. The least that "credit" can mean in this file |
| `no_credit_no_gap` | none | `c ≤ S + 0 ↔ c ≤ S`. At zero credit the two menus coincide, so a model without credit cannot express the mechanism at all |
| `ranking_flip_needs_no_shortfall` | none | both blueprints affordable at `S = 2` **and** the ranking still flips at 2. Self-correction, recorded as a theorem |
| `starting_B_forecloses_A` | none | `residualAfterB 1 < 1` |
| `residual_after_B_is_exhausted` | none | `residualAfterB 2 = -1` |
| `A_goodsFeasible` | none | `goodsFeasibleBp .A` — at the file's savings level the one-stage blueprint's claim on the input (one unit) fits |
| `B_not_goodsFeasible` | none | `¬ goodsFeasibleBp .B` — the two-stage blueprint's claim (two units) does not |
| `unfinishable_wins_iff_below_threshold` | `0 < R` | `(∃ p, ¬ goodsFeasibleBp p ∧ ∀ q ≠ p, pvBp q R < pvBp p R) ↔ R < 2`. **The menu-wide present-value winner is an unfinishable blueprint exactly below the threshold.** An equivalence, so it also says nothing at or above the threshold produces that winner. This replaces `feasible_menu_is_safe` as the file's claim about choice, because that one was a maximum-existence tautology |
| `no_boom_above_threshold` | `0 < R`, `2 ≤ R` | no blueprint is both goods-infeasible and the menu-wide winner. The contrapositive half, stated on its own because it is the half that bounds policy readings |

All twenty: `[propext, Classical.choice, Quot.sound]`.

Amendment round (2026-12-03), after two adversarial reviews of this file (`deleg_56062e86`,
leaf agents `sa-0-6e9a9a75` and `sa-1-e4e2389a`). `feasible_menu_is_safe` is demoted to
housekeeping: a maximum of a function on a finite set lies in the set, and the reviewer was
right that the row above overstated it — its docstring now says what it is. `sunk_monotone`
is kept only as a foil. `ranking_flip_needs_no_shortfall` records the reviewer's decisive
test: with `S = 2` both blueprints are affordable and the present-value ranking still flips
at 2, so the flip is a fact about discounting dated costs and **not** a feasibility fact;
the step from "cheap money re-ranks the menu" to "cheap money causes a boom" requires the
unmodelled premise that a chooser may start what the goods cannot pay for, which is why
`credit_enlarges_menu_iff_shortfall_exists` and `no_credit_no_gap` exist and why `L` is a
parameter of this file rather than a result of it.

Faithfulness note, taken from the primary text and not from a model. The paragraph
immediately following the simile, printed p. 558, says the opposite of what our model
predicts at the turning point: "raw materials, primary commodities, half-finished
manufactures and foodstuffs are not lacking at the turning point at which the upswing turns
into the depression. On the contrary, the crisis is precisely characterized by the fact that
these goods are offered in such quantities as to make their prices drop sharply." Mises's
mechanism is an *overestimation* of an available stock, not a rate-driven selection, and he
asserts no threshold rate in the passage. His subject is the entrepreneurial class in
aggregate, whose coordination failure needs complementarity that a one-builder, two-blueprint
model cannot express. The file header states all three divergences. **Do not describe this
file as a formalization of the Austrian business-cycle theory**; it is a feasibility-and-
selection mechanism in the shape of his simile.

Modelling assumptions this file makes, stated where a referee can hit them: one
homogeneous physical input good (the stuff burned while building); a payoff `V` taken as
exogenous data, which is doing real work in the witness since `B` is attractive because
it pays 3; no prices, no equilibrium, no interest-rate *determination* (the rate is an
input, not an outcome). The pre-Lean notes in `drafts/BRICKS-NOTES.md` record that a
constant-payoff version of the "boom destroys value" claim is automatically true and
therefore worthless, which is why the rate channel is load-bearing here.

Gate note from the Kiyotaki–Wright file: R3 used to assert the axiom set EQUALS
`[propext, Classical.choice, Quot.sound]`, which turned the two most constructive
results in the corpus (`trades_symmetric`, `barter_is_not_a_medium`: no axioms,
one of them not even Choice) into failures. R3 is now a SUBSET test, the
self-test still fires on `sorryAx` and on a planted user axiom, and the failure
message names the offending axiom.

---

# The demand declarations (`Econ/Demand.lean`)

Rothbard, *Man, Economy, and State* ch. 2, printed pp. 120 and 124–125; opened and
grep-verified by the `deleg_c1904fbf` reader, with the quoted sentences re-checked here
(see `docs/citations.md` §4c, which also records that the popular sentence "the demand
curve can never run up and to the right" gets **zero** hits and must not be quoted).
Model: one good, integer units, a numeraire left unspent, and a preference given as a
ranking into `ℕ` — complete and transitive by construction, since a ranking is a linear
order on the image. The one behavioural axiom is `Pref.money_mono`: more money left over
is strictly better.

| Declaration | Needs | Reads as |
|---|---|---|
| `one_unit_law_of_demand` | `propext, Quot.sound` | **The result.** With income buying at most one unit, "did not buy at the low price" and "did buy at the higher price" are jointly impossible. Used: feasibility, `money_mono`, and nothing about how the good is ranked |
| `one_unit_law_of_demand'_exists` | `propext, Quot.sound` | Same with the optimal quantity existentially quantified rather than assumed to spend all income; the spending-all-income step is itself a consequence of `money_mono`, so the theorem does not smuggle in a "saturating money" assumption |
| `giffen_monotone` | **no axioms** | The counterexample's table is strictly increasing in money left over, in every row. Checked exhaustively. Without this row the counterexample proves nothing |
| `giffen_demand_rises` | `propext` | At price 2 the bundle "one unit, 4 left" outranks every feasible bundle; at price 3 the bundle "two units, 0 left" does. Demand rises with price |
| `giffen_reversal_is_strict` | `propext` | The inequalities are strict against the best rival purchase in each of the other quantities, so this is a reversal, not a tie to be explained away |
| `giffen_feasible` | no axioms | The two chosen purchases are affordable at the stated prices and income. Trivial on purpose: it is here so the counterexample cannot be dismissed as infeasible |
| `giffen_cycle_leg_missing` | no axioms | **Why the two halves differ.** At the low price, "buy two" is affordable, so the price-2 choice constrains it; at the high price, "buy one as chosen at price 2" is not affordable (`1·3 + 4 = 7 > 6`), so the second leg of the one-unit cycle does not exist. The distinction is about affordability, not about utility |
| `r0_6`, `r1_le`, `r1_3`, `r1_4`, `r2_le` (no axioms); `r0_lt`, `r0_gt`, `r1_gt`, `r2_gt` (`propext, Quot.sound`) | as noted | The nine row facts that spell out the counterexample table quantity by quantity (`grank q m` for the three relevant rows), each a `decide` check. Housekeeping; they exist so `grank_mono` and the optima below are read off a table the reader can audit line by line |
| `extends_giffenRank` | **no axioms** | **The repair to C11.** `grank` (a function `ℕ → ℕ → ℕ`) agrees with the original finite `giffenRank` on all 21 grid points, so extending to the whole quadrant changed no value that was already on the books — checked by `decide` |
| `grank_mono` | `propext, Quot.sound` | `grank` is money-monotone on **all of `ℕ × ℕ`**, not just the truncated grid, so it instantiates the model's `Pref` structure honestly |
| `Pg` (instance data) | no axioms | The counterexample as a real `Pref` (rank `grank`, monotonicity `grank_mono`) — the object the two halves of the file finally share |
| `giffen_optimum_price2` | `propext, Quot.sound` | Over the **full** budget set at price 2 (all quantities, including the 3-unit bundle a first version deleted), `(1,4)` is optimal |
| `giffen_optimum_price3` | `propext, Quot.sound` | Over the full budget set at price 3, `(2,0)` is optimal |
| `two_unit_law_is_false` | `propext, Quot.sound` | **The counterexample, in the file's own framework.** `Pg` chooses 1 unit at price 2 and 2 units at price 3, both over full budget sets — the refutation of the many-unit law *without* a value scale. This is what the README's "refuted" sentence is now licensed by; before C11 it was asserted by a `Fin`-bounded table that was never a `Pref` |
| `ladder_never_rises` | `propext, Classical.choice, Quot.sound` | **Rothbard's premise, done right.** A buyer with a maximum buying price per unit (`bestBuy` against a ladder `V`) never demands more as price rises. No monotonicity of `V` is assumed — willingness to pay alone already forces it. This closes the gap the earlier draft wrongly said stayed open |
| `this_buyer_has_no_ladder` | `propext, Classical.choice, Quot.sound` | **The hinge.** No ladder `V` represents `Pg` (`RepresentedBy Pg V → False`): at price 2 the chosen `(1,4)` beats the affordable `(2,2)` (second unit's maximum buying price < 2), at price 3 the chosen `(2,0)` beats the affordable `(1,3)` (same quantity > 3) — a ranking contradiction on the exact object the value-scale argument needs. Our counterexample is not one of Rothbard's buyers |

**Modelling assumptions, stated where a referee will hit them.** Two dimensions only (the
good, and a composite numeraire), so income and substitution effects are not separable and
this is not a statement about the Slutsky equation. Quantities are integers over a finite
range for the original `giffenRank`, but `grank` extends that table to all of `ℕ × ℕ` with
no value changed on the grid (`extends_giffenRank`) and is money-monotone there
(`grank_mono`), so `Pg` is a genuine `Pref` and `two_unit_law_is_false` is proved over full
budget sets, not a truncated grid; `decide` still discharges every check, so the counterexample
remains an explicit table rather than a preference with a formula. `optimum` is *an* optimum, not a
unique one, except where strictness is proved separately. Nothing in the file assumes
continuity, differentiability, convexity, or diminishing marginal utility — that absence
is the point of the file, not an oversight.

**Attribution discipline.** The file proves a theorem *about* a claim Rothbard makes and
a counterexample *to* the general version of that claim. It does not assert that
demand curves usually slope up, that Giffen goods are common, or that Rothbard's economics
is wrong. The claim is that the one-unit case follows from
the action axiom plus one behavioural axiom, and that the many-unit case does not follow from
those alone. An earlier draft of this section said the premise Rothbard named was "not the one
that closes the gap"; that is retracted (`docs/citations.md` §3, C8). Given a value scale — a
maximum buying price per successive unit, which is what he actually assumes — the gap closes
(`ladder_never_rises`), and our two-unit buyer is not a value-scale buyer (`this_buyer_has_no_ladder`).
The surviving finding is weaker and true: his value-scale premise is load-bearing.

---

# The aggregate declarations (`Econ/Aggregate.lean`)

| `individually_undersized_sum_exceeds` | none beyond `0 < F` | three plans, each strictly positive and strictly below the whole fund `F`, summing above `F`. The impossibility is a property of the list |
| `fair_division_is_feasible` | `0 < n`, `0 ≤ F` | a `1/n` share cap per plan guarantees the sum fits. The only per-plan rule in the file that protects the aggregate, and its cap depends on `n`, which no individual planner observes |
| `per_plan_cap_at_the_whole_fund_is_not_enough` | `0 < F` | two halves in one conjunction: capping each of two plans at the whole fund does not protect the fund, capping each at half of it does |
| `delusion_needs_no_oversized_plan` | `0 < F`, `0 < L` | plans individually affordable under the real fund `F`, admissible under the perceived `F + L`, jointly over the real fund. No plan is too big and no plan violates the perceived bound |
| `one_more_sound_plan_can_break_the_fund` | `0 < F` | a feasible set of plans, then one more plan (`0 < q < F`) that makes the set infeasible. Nothing about the earlier plans changed |
| `removing_any_single_plan_repairs_it` | `0 < F` | overflow with all three pairwise sub-sums inside the fund: no single plan is the culprit |

All six: `[propext, Classical.choice, Quot.sound]`.

Mises, *Human Action* ch. XX §6 — the passage cited in the file header ("deluded by the
cheap money, they act as if `r + p₁ + p₂ + p₃ + p₄` were available... They outbid one
another in competing for a share of a supply of capital goods which is insufficient for the
realization of their overambitious plans"). Cited by chapter and section: the `pdftotext`
page footers jump from 554 to 558, so the printed page cannot be pinned from this extract.

**Scope, stated where a referee will hit it.** These are arithmetic facts about sums. The
file contains no price, no money stock, no bank, no agent, and no belief attribution: in
`delusion_needs_no_oversized_plan` the enlarged fund appears only as a bound the plans
comfortably satisfy, so the theorem does not assert anyone was deceived. What the file does
not settle is whether a change in the interest rate moves plans from the safe per-plan rule
to the unsafe one; that needs a demand-for-funds function, and there is none here. The
bidding process in Mises's sentence is not modelled in any form.

---

---

# The shape declarations (`Econ/Shape.lean`)

Mises, *Human Action* ch. XX §6 (printed p. 557): "our master-builder's fault was not
overinvestment, but an inappropriate employment of the means at his disposal." An
adversarial review of `Econ/Structure.lean` (deleg_56062e86, leaf `sa-1-e4e2389a`) proved
that the file cannot express this: its feasibility predicate is one sum against one lump
stock, so equal totals are equally feasible by construction. `Econ/Shape.lean` supplies the
missing object — a dated supply, with feasibility required at every prefix — and then proves
both halves of the distinction: a lump test cannot see shape, and a dated test can.

Two stages is the whole phenomenon; more stages add cases, not content. No credit, no money,
no rate, no actor and no belief appears in the file. Reals are unrestricted rather than
nonnegative because no result needs the restriction, and a hypothesis never used would itself
be a small dishonesty.

| Declaration | What it needs | Reads as |
|---|---|---|
| `prefix_implies_lump` | none | `stageOK a s → lumpOK a s.supTotal`. The dated test is a real tightening, not a reformulation |
| `lump_does_not_imply_prefix` | none | a plan can fit the total and still be unexecutable, because it wants everything at stage 1 while supply arrives later |
| `shape_matters` | none | two plans with **equal totals**, one executable against a dated supply and one not. A fact about dated vs. undated feasibility. **Not** Mises's own mechanism: his builder overestimates the supply (a lump error), our failure is timing at a sufficient total — see the file's "where this model is NOT Mises's mechanism" section |
| `lump_cannot_see_shape` | equal totals | `lumpOK a S ↔ lumpOK b S`. The lump test, as an instance of the general fact below |
| `total_only_blind` | equal totals | `∀ feasibility : ℝ → Prop`, `feasibility (a's total) ↔ feasibility (b's total)`. **The general negative, properly stated**: any test that is a function of the total alone is blind to the profile. An earlier draft claimed this only for `lumpOK`; this is the theorem the README's "under any total-only test" sentence asserts |
| `dated_test_can_see_shape` | none | equal totals with `stageOK a s ↔ ¬ stageOK b s`. The contrast stated as a pair of theorems rather than as a comment |

All six: `[propext, Classical.choice, Quot.sound]`.

---

# The pipeline declarations (`Econ/Pipeline.lean`)

Hayek, *Prices and Production* (2nd ed. 1935), "A Reply to a Criticism" §II, printed p. 139,
opened by me in `~/.hermes/cache/scratch/hayek/pp.txt` lines 4788–4796 (see
`docs/citations.md` §4d for the verbatim quote and the fact that our earlier locator and our
"iff" framing were both ours rather than his). One process winding down (`needA`: 10, 6, 2),
one starting at date 1 (`needB`: 5, 2), a fund falling at a constant rate, feasibility defined
as covering each live date.

The result worth reading is the pair `tight_sustainable_is_instantaneous_decay` and
`buffered_sustainable_exceeds_instantaneous_decay`: Hayek's one-period statistic reads the true
maximum exactly at the tight budget and undershoots it once there is slack.

| Declaration | What it needs | Reads as |
|---|---|---|
| `falloff_faster_than_need_decay_covers` | none | the need falls at 4, the fund falls at 5, and every live date is still covered. This refutes Hayek's *identification* of the maximum safe fall-off with the instantaneous need-decay (4); it does not refute his literal only-when |
| `buffered_sustainable_exceeds_instantaneous_decay` | none | with a buffer (`S₀ = 12`) the maximum sustainable fall-off is **above** the current decay rate of the need |
| `tight_sustainable_is_instantaneous_decay` | none | at the tight budget (`S₀ = 10`) the maximum sustainable fall-off **equals** the current decay rate. Hayek's claim, true here and only here |
| `feasible_at_sustainable` | `10 ≤ S₀` | the maximum is attainable: `covers S₀ (dmax S₀)` |
| `not_feasible_above_sustainable` | `dmax S₀ < d` (no budget guard — it holds for every `S₀`; a `10 ≤ S₀` hypothesis was removed as unused) | nothing above the maximum is attainable. With the row above this makes `dmax` a maximum in the literal sense on the `S₀ ≥ 10` domain |
| `covers_iff` | none | the general fact the file runs on: `covers S₀ d ↔ (10 ≤ S₀ ∧ d ≤ dmax S₀)`. Above `S₀ = 10` the feasible fall-offs are exactly `(-∞, dmax S₀]`; below it the feasible set is empty (date 0 uncoverable), which is why every "maximum" statement is guarded |
| `downward_closed` | `10 ≤ S₀`, `d ≤ dmax S₀` | any slower fall-off than the maximum also covers; one line off `covers_iff` |
| `dmax_at_two_budgets` (renamed from `binding_date_switches_at_the_tight_budget`) | none | `dmax 10 = 4` (the two arms tie at `S₀ = 10`) and `dmax 12 = 5` (the later-date arm governs). Two point evaluations of `dmax`, not a proved switch: at the tight budget the arms tie so no date is uniquely binding, and where they cross is a property of the chosen `10,6,2` schedule, not a theorem over `S₀` |
| `aggregate_need_rises_when_a_process_starts` | none | one process starting at date 1 and aggregate need goes 10 → 11 |
| `need_decay_can_be_negative` | none | so "the rate at which the need for capital decreases" is negative, and "falling faster than it" is satisfied by every positive fall-off |
| `instantaneous_reading_misses_a_failure` | none | the false-negative twin: a decelerating wind-down (10, 6, 3), `S₀ = 10`, `d = 3.9` is *slower* than the instantaneous decay (4) so Hayek's at-any-moment test sees no danger, yet date 2 is uncovered (`2.2 < 3`). With the buffer's false-positive this is the pincer: the instantaneous reading of "this rate" is wrong in both directions |
| `nothing_is_due_after_completion` | none | `needA 3 = 0` by `rfl`: a definitional unfolding, not a finding. Flagged how little it carries — the post-completion value reaches no other theorem (the apparatus is blind to dates past 2), so the "through date 3" fork is a modelling choice, not a dependency of any result |

All twelve: `[propext, Classical.choice, Quot.sound]`.

**What is not in the file, stated so a referee finds it early.** The level comparison "the
pipeline completes iff the fund covers every live date" is the *definition* of `covers`, not a
theorem: the bridge from "covered" to "completed" is a modelling assumption. No interest rate,
price, bank, or agent appears. One winding process plus one starting process is the entire
structure; Hayek's overlapping stages are not modelled.

---

# The overlapping-process declarations (`Econ/Processes.lean`)

Motivated by Hayek's three-way split of the fund (printed p. 139, opened — see
`docs/citations.md` C19). A process is a dated requirement schedule; an economy is a `List` of
them; `aggregate procs t` is their dated sum; `feasible` checks the fund against the aggregate on
the same three live dates `Econ/Pipeline.covers` uses. Processes are *given*, never chosen: no
price, no interest rate, no agent, and nothing in the file starts a process.

| Declaration | What it needs | Reads as |
|---|---|---|
| `aggregate_cons` | none | housekeeping: the dated sum of a cons list is the head plus the sum of the tail |
| `aggregate_nil` | none | housekeeping: the dated sum of no processes is zero |
| `needA_is_three_processes` | none | Pipeline's buffer schedule `(10,6,2)` is the pointwise sum of three winding-down processes `(6,4,1)+(3,1)+(1,1,1)` |
| `decomposition_not_unique` | none | the same schedule is also `(4,4,2)+(4,1)+(2,1)`: feasibility is a statement about sums, so the fund cannot distinguish the two economies. Distinctness of the trios is a separate statement (`decompositions_differ`); the pair is what the name means |
| `needC_is_three_processes` | none | Pipeline's missed-failure schedule `(10,6,3)` is `(6,4,2)+(3,1,1)+(1,1)`, and no summand is ramping up |
| `three_process_buffer_covered` | none | that three-process economy is covered at `S₀ = 12`, `d = 5`: the buffer is not a single-process artifact |
| `three_process_missed_failure_fails` | none | the other three-process economy is not covered at `S₀ = 10`, `d = 3.9`: the false negative is not a single-process artifact either |
| `aggregate_noninc_of_processes_noninc` | `∀ p ∈ procs, p 1 ≤ p 0` | a sum of pointwise nonincreasing schedules is nonincreasing (`ℝ` linearity only; no economics in the proof) |
| `rising_aggregate_needs_a_ramping_process` | `aggregate procs 0 < aggregate procs 1` | the date-0 instance of `rising_step_needs_a_ramping_process`, kept under the name the README uses |
| `feasible_of_feasibleEveryDate` | `∀ t, aggregate procs t ≤ S₀ - t·d` | the three-date window is the sound half of an every-date predicate: covering every date covers dates 0, 1, 2 |
| `window_misses_a_late_bill` | none | the converse fails: a schedule billing nothing on dates 0-2 and 100 at date 3 is `feasible` at `S₀ = 10`, `d = 1` and is not feasible on every date (100 against a fund of 7) |
| `decompositions_differ` | none | `billSq0`, the sum of squared date-0 bills, is invariant under reordering and separates the two trios (46 against 36), so `[procA,procB,procC] ≠ [procD,procE,procF]` in no order |
| `aggregate_noninc_step` | `∀ p ∈ procs, p (t+1) ≤ p t` | the sum fact at an arbitrary date `t`, not only at 0 |
| `rising_step_needs_a_ramping_process` | `aggregate procs t < aggregate procs (t+1)` | its contrapositive at an arbitrary date |

All fourteen: `[propext, Classical.choice, Quot.sound]`.

**What is not in the file, stated so a referee finds it early.** `feasible` inspects dates 0, 1, 2
only — the same three-date window Pipeline commits to; a schedule with a later live date is out of
scope by that choice, not by a theorem. No process is chosen or started, so
`rising_aggregate_needs_a_ramping_process` is a fact about sums and its economic reading ("a new
process has begun") is a reading, logged in C19. `Process` is unrestricted `ℕ → ℝ`: no
nonnegativity or finite-support hypothesis, because no result above needs one.


---


# One metric, two scarce things (`Econ/Calculation.lean`)

Mises's 1920 calculation argument, read as a theorem about a metric's resolution rather than
as a political claim. The source passage is opened in `docs/citations.md` C20 (printed p. 28).
Nothing in this file mentions ownership, value, or socialism; see C20 for what we refuse to
claim and for the retired "only binding constraint" slogan.

| Declaration | What it needs | Reads as |
|---|---|---|
| `metric_decides_iff_constant_on_fibres` | none | a score can decide a predicate **iff** the predicate is constant on the score's fibres — the exact condition, and the only "if and only if" this file states |
| `no_metric_only_criterion` | none | derived from the row above: if the score ties two bundles that feasibility separates, no test on the score decides feasibility |
| `hours_number_decides_the_material_free_slice` | `propext` | with the second factor absent from every candidate, the labour number decides — a sufficient case, labelled as one |
| `mises_PQ_equivalent_in_labour_terms` | none | his numbers: P = 8 h + 2 `a`, Q = 9 h + 1 `a`, both 10 socially necessary hours |
| `mises_PQ_differ_in_material` | none | and they differ in material: `Q.mat < P.mat` |
| `pq_feasibility_differs_at_S₀` | none | at supplies `⟨9, 1⟩` (ours) Q is executable, P is not |
| `labour_metric_cannot_decide_material_scarcity` | none | Mises's first defect as a theorem: no criterion on embodied labour decides executability |
| `equal_hours_unequal_executability` | none | 10 hours each, but the skill-hungry task exceeds the skilled supply |
| `hours_metric_cannot_decide_quality_scarcity` | none | the κ = 1 case of his second defect: no criterion on a headcount of hours decides executability (the shared shape with the material case is ours, not his) |
| `no_skill_ratio_decides_quality_scarcity` | `0 < κ` | his word "arbitrary" (lines 1461-1464) is a quantifier: for **every** positive conversion ratio κ, the metric κ·skilled + plain ties an executable task ⟨5,10⟩ with an unexecutable one ⟨0,5κ+10⟩ against S₁ |
| `rent_restores_the_ranking` | none | pricing the material at ρ, `valueAt ρ P > valueAt ρ Q ↔ 1 < ρ`: the gap is exactly ρ − 1, so his value ranking is a positive scarcity rent; the labour metric is the ρ = 1 slice. Rent *formation* is still not modelled |

Eleven results here; eight depend on no axioms, two on `propext, Classical.choice, Quot.sound`, and one on `[propext]` alone, and the ledger's axiom column was re-read against `#print axioms` after the deletion. One result was **removed** by adversarial review: `unit_of_a_costs_one_hour` was `embodied 1 ⟨0, 1⟩ = 1 := rfl`, a definitional unfolding of our own definition carrying a docstring that credited Mises with it. Two were **renamed to what they assert**: `one_factor_world_metric_decides` → `hours_number_decides_the_material_free_slice` (its witness is wrong off the slice: at `S₀`, `⟨0, 2⟩` has `embodied 1 = 2 ≤ 9` and fails `fits`) and `mises_PQ_feasibility_differs` → `pq_feasibility_differs_at_S₀` (the separating supply is ours). And `metric_decides_iff_constant_on_fibres` is now labelled a known fact: it is the Prop-valued case of mathlib's `Function.FactorsThrough` (`Logic/Function/Basic.lean:846`, `factorsThrough_iff` at `:895`, both checked in the pinned tree); our axiom-free proof is kept, the discovery claim is not.


# Counting the same surplus three times (`Econ/LossImputation.lean`)

Wieser's arithmetic against Menger, *Natural Value* Book III ch. iv, printed pp. 83–85, opened in
`docs/citations.md` C21. These theorems are about the procedure **as Wieser reports it**; whether
Menger's own *Principles* does this is a separate question about a different book and is not
settled here, which is why no declaration carries Menger's name.

| Declaration | What it needs | Reads as |
|---|---|---|
| `sum_erase_eq_total_sub` | none | bookkeeping: mathlib's `Finset.sum_erase_eq_sub` at `s = Finset.univ`, kept named because two proofs use the instance. The earlier cell here claimed the lemma was absent from the pinned library — **that claim was wrong**, corrected in C21 |
| `lossImputationTotal_eq` | none | the accounting identity: summing each element's loss gives `nR` less `(n − 1)` copies of the outside total, since each re-employment is counted in every loss but its own |
| `lossImputation_excess_eq_pred_mul_surplus` | none | **our n-general form of his footnote** (he states the single instance "three times instead of only once", n = 3): the excess over the return is `(n − 1)` copies of the undivided surplus `R − Σw` |
| `lossImputation_exceeds_return` | `2 ≤ n`; `Σw < R` | with several elements and a positive surplus the reckoning exceeds the return of the combination under consideration. Both hypotheses are load-bearing: at `n = 1` the reckoning equals `R` exactly, and dropping `Σw < R` is refuted by three elements at 20 each |
| `lossImputation_exact_iff` | none | and it is exact **iff** there is one element or no surplus — the missing condition, not a vagueness |
| `less_fallback_higher_valuation` | `2 ≤ n`; `Σw₂ < Σw₁` | the reported half of Wieser's p. 84 passage: better outside options make the reckoned total smaller. The `2 ≤ n` is needed — at `n = 1` every reckoning equals `R`, so no strict ordering is available |
| `wieser_outside_return` | none | his stipulation: three elements at 3 each = 9 |
| `wieser_surplus_is_one` | none | "In our example the surplus equals 1 (10-9)" — the number the excess is a multiple of, stated rather than left implicit |
| `wieser_loss_per_element` | none | "The loss, therefore, amounts finally to 4, and this is true indifferently of any of the three goods" |
| `wieser_total_is_twelve` | none | "12, then, is the value of the three taken together" |
| `wieser_excess_is_two` | none | "thus calculating two units too many" — 2 = (3 − 1) × 1 |
| `lossImputationTotalWithResidual_eq` | none | with a surviving share `rho i` per breakage the reckoning is `nR - (n-1)Σw - Σrho`: the outside options still get counted `n-1` times, and each survivor is subtracted once. `rho` carries **no** guardrail in this file (no `0 ≤ rho ≤ R`), so these are identities over a free parameter, not a model with a reading forced |
| ~~`lossImputationTotal_eq_zero_residual`~~ | — | **deleted 2026-12-04**: a one-`simp` unfolding of four definitions, shipped as a counted result against this repo's own rule, with no use sites. Its content — the section's first reckoning *is* the zero-residual case — is definitional and needs no theorem |
| `lossImputation_excess_with_residual` | none | the excess over the return is `(n-1)(R - Σw) - Σrho` — the surplus copies less what stays standing |
| `lossImputation_exceeds_return_with_residual_iff` | none | `R <` the reckoning `↔ Σrho < (n-1)(R - Σw)`. The over-count is not unconditional: it is a statement about how much survives. Renamed from `residual_exceeds_return_iff`, which named a residual as the thing exceeding nothing |
| `lossImputation_equals_return_with_residual_iff` | none | the equality locus: the reckoning lands exactly on the return `↔ Σrho = (n-1)(R - Σw)`. On his three elements `rho ≡ 2/3` is exact with a positive surplus, so exactness in this family has its own locus |
| `survival_at_the_surplus_is_the_outside_total` | none | set each survivor to the whole surplus — which is 1 on his numbers, so this **is** `wieserResidual` — and the reckoning is exactly the outside total, for every `n`, `R`, `w`. The honest read of the 9 below |
| `outside_options_shrinking_restores_the_excess` | `1/6 < δ` | his p. 84 sentence about co-operating goods (“deprive the others also of a portion of their effect”) formalized: shorten each re-employed element's outside option from 3 to `3 - δ` and the reckoning is `9 + 6δ`, back above 10. The relaxation the text points at runs the other way from `rho` |
| `wieser_residual_total_is_nine` | none | his three elements, his outside options, a surviving unit of **our** choosing (his example assumes none): the reckoning comes to 9, not 12 |
| `wieser_residual_understates_return` | none | and 9 < 10. What reverses is the **sign of (reckoning − return)**: the surplus copies his footnote complains of are still in the arithmetic, at −1 = 2 − 3 (`lossImputation_excess_with_residual`). The earlier wording here said his complaint itself reverses, and that was wrong |

# The least important use (`Econ/MarginalValue.lean`)

Menger's law of value, on his own example. The point of the file is that his four quoted values come
from one construction, and that the rule's output is invariant under re-labelling importance — so the
model must be ordinal, and a differentiable-utility encoding is a different theory.

Ten needs, ranked 10 down to 1 by `needRank`; `secured Q` is the greedy set of satisfactions available
at `Q` units; `forgoneWithOneFewer Q` is his operational question; `unitValue Q` is the importance of
what that difference contains.

| Declaration | What it needs | Reads as |
|---|---|---|
| `greedySet_invariant_under_strictMono` | none | **the ordinal content**: any strictly increasing re-labelling of importance leaves the secured set identical, so the rule's answer carries no cardinal information |
| `secured_eq_univ_of_ge` | none | at least ten units secures every satisfaction the good can serve |
| `forgone_eq_singleton` | none | between 1 and 10 units, dropping one unit costs exactly one satisfaction — the rank `11 − Q` one |
| `unit_value_eq` | none | so a unit's value is `11 − Q`, computed, over the whole range his rule speaks on (his rule + our extrapolation, labelled) |
| `seven_units_secures_seven` | none | his stipulation read off the construction: 7 units secure 7 satisfactions |
| `menger_value_table` | none | his four sentences, checked: 7 → 4, 5 → 6, 3 → 8, 1 → 10 |
| `unit_value_positive_iff` | none | **the scarcity threshold**: positive value exactly between one unit held and every need provided for |
| `unit_value_of_surplus` | none | the free good: eleven units for ten needs, and a unit is worth nothing |
| `unit_value_strictly_decreasing` | none | scarcer is dearer, strictly, over the whole range |
| `menger_total_value_rises_as_supply_falls` | none | **ours, not his**: two extra units cost twelve units of total value in his numbering |

All ten: `[propext, Classical.choice, Quot.sound]`. Nothing about prices, exchange, other agents
or money appears; those are later chapters and separate map rows.

# Gate probe declarations

`Verified/Check.lean`. Three ordinary true propositions whose only job is to be a
clean control: the gate must accept them, which is what shows the sorry and axiom
detectors discriminate instead of always failing. Same axiom set for all three.

| Declaration | What it needs | Reads as |
|---|---|
| `sq_add_ge_four_mul` | none | `(a+b)² ≥ 4ab` for all real `a, b`; `nlinarith` off `sq_nonneg (a-b)` |
| `gauss_sum` | none | `2 · ∑ k ≤ n, k = n(n+1)` — Gauss's triangular sum — proved by induction from scratch via `Finset.sum_range_succ` |
| `two_dim_cs` | none | Cauchy–Schwarz in two dimensions: `(ac+bd)² ≤ (a²+b²)(c²+d²)` for all real `a,b,c,d`; `nlinarith` off `sq_nonneg (ad−bc)` |

The six planted **failure** shapes live inside `scripts/check.sh` rather than in a
source file: they are meant to fail, and a failing file left in the tree would break
`lake build` permanently.

# Wieser's imputation system (`Econ/ImputationSystem.lean`)

## Source: Wieser, *Natural Value* (1893), printed pp. 88-89 and 101

`Econ/ImputationSystem.lean`. His three equations, his answer, and the case he warns
about. The numerals, the equations and the solution are his, quoted in the file header
with line numbers in the scan; the matrices, the word "determinant" and the uniqueness
proof are ours, and so is the one-equation example he describes but does not compute.
His assertion that the counting condition "is certainly fulfilled" in the actual field of
production is not formalized and not approached.

| Declaration | What it needs | Reads as |
|---|---|---|
| `wieser_system_satisfied` | none | `A.mulVec wieserSolution = b`: 1·40+1·60 = 100, 2·40+3·70 = 290, 4·60+5·70 = 590. Each row is one combination's return paid out in full by its inputs' contributions, so this is also his exhaustion sentence for his three combinations |
| `A_det_is_neg_twenty_two` | none | `A.det = -22`, computed by `Matrix.det_fin_three`; non-zero is all the rest needs |
| `imputation_unique` | none | any `v` with `A.mulVec v = b` equals `![40, 60, 70]`. Rows extracted by `congrFun` at each index (the extraction needs the `vecHead` normalization to be accepted back by `exact`; see `docs/citations.md` C23), then `linarith` for z = 70, x = 40, y = 60 |
| `one_equation_never_determines` | none | for `C = !![1, 1]` and `c = ![100]` there are `v ≠ w` with `C.mulVec v = c = C.mulVec w`: (40, 60) and (50, 50). Fewer bills than unknowns closes the books and determines nothing |

All four depend on `[propext, Classical.choice, Quot.sound]` and nothing else; no `sorry`.

# Von Neumann's minimax theorem (`Econ/Minimax.lean`)

## Source: von Neumann (1928); Sion (1958); route via mathlib's `Sion.exists_isSaddlePointOn`

`Econ/Minimax.lean`. Von Neumann's minimax theorem for finite two-player zero-sum games,
proved by instantiating Sion's fixed-point theorem to the bilinear payoff on a hand-rolled
simplex. The `mixed` and `pay` definitions are those of `drafts/SimplexSpike.lean`,
verbatim; that spike settled the representation question (mathlib's point-set simplex is
deprecated at this pin and its replacement is a type of formal convex combinations, not a
`Set`, so it does not fit Sion's `Set`-based API). The theorem is classical and is not
claimed as new; the contribution is the machine-checked certificate and the finite-game
specialization, which the pinned mathlib does not carry as a standalone theorem. Neither
original was opened — no verbatim quotation is made anywhere in the file — so there is no
reconstruction-vs-encoded question; the route is mathlib's `Sion.exists_isSaddlePointOn`,
verified present at the pin.

| Declaration | What it needs | Reads as |
|---|---|---|
| defs: `Minimax.mixed`, `Minimax.pay` | definitions, not theorems | `mixed n` is the probability simplex on `Fin n` (nonnegative vectors summing to 1); `pay A p q` is the bilinear expected payoff of matrix game `A` when the row player mixes `p` and the column player mixes `q` |
| `Minimax.nonempty_mixed` | `NeZero n` | the simplex on `n ≥ 1` pure strategies is inhabited: the uniform mix |
| `Minimax.convex_mixed` | none | the simplex is convex |
| `Minimax.compact_mixed` | none | the simplex is compact (closed inside the cube) |
| `Minimax.pay_eq_dot` | none | the payoff re-associates to the row-major dot product |
| `Minimax.pay_eq_dot_right` | none | the payoff re-associates to the column-major dot product |
| `Minimax.pay_left_combo` | none | the payoff is affine in the row mix |
| `Minimax.pay_right_combo` | none | the payoff is affine in the column mix |
| `Minimax.continuous_pay_left` | none | the payoff is continuous in the row mix |
| `Minimax.continuous_pay_right` | none | the payoff is continuous in the column mix |
| `Minimax.lsc_pay_left` | none | Sion obligation: row payoff lower semicontinuous on the row simplex |
| `Minimax.usc_pay_right` | none | Sion obligation: column payoff upper semicontinuous on the column simplex |
| `Minimax.quasiconvex_pay_left` | none | Sion obligation: row payoff quasiconvex on the row simplex (affine, so sublevel sets convex) |
| `Minimax.quasiconcave_pay_right` | none | Sion obligation: column payoff quasiconcave on the column simplex (affine, so superlevel sets convex) |
| `Minimax.exists_saddle_point_mixed` | `NeZero m`, `NeZero n` | the headline: every finite matrix game has a saddle point in mixed strategies, via `Sion.exists_isSaddlePointOn` |

All fourteen theorems depend on `[propext, Classical.choice, Quot.sound]` and nothing else; no `sorry`. The two nonemptiness hypotheses are load-bearing, not decoration: the battery `mixed 1` is inhabited and `mixed 0 = ∅` (both checkable by `decide`) shows the theorem would be vacuous on the empty game.
