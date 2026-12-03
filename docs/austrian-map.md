# The Austrian claims, one at a time

Austrian economics is usually argued as a temperament: a school people either belong to
or mock. That is a bad way to do mathematics, because the school is not one claim, it is
a bundle of claims with radically different logical strength sitting under the same flag.
Some of them are theorems about finite structures, provable in an afternoon. Some of them
are empirical generalizations nobody has ever stated precisely. Some are statements about
what a *definition* permits, which are neither empirical nor deep. And some turn out, on
reading, to be claims about the reader's information budget rather than about the
economy.

So we did the boring thing. We opened the primary texts — not the summaries, not the
polemics for either side — and listed every assertion that has mathematical content,
then asked of each: is this provable from its own assumptions, is it an identity, is it
empirical, or is it a claim about a model rather than a claim about the world? The result
is the table below. It is the most useful thing in this repository, because it is the
part that ends arguments rather than relitigating them.

Nothing here is claimed to have been *proved* unless it has a row in
[`docs/ledger.md`](ledger.md), which means a machine checked it. The labels are:

| Label | Meaning |
|---|---|
| **PROVED HERE** | A theorem in this repo, with a ledger row and an axiom set |
| **PROVABLE, NOT YET DONE** | Precisely statable today, and reachable with the library we pin. A task list, not an opinion |
| **IDENTITY** | True by definition of the objects. Worth formalizing only to stop downstream claims being sloppy |
| **EMPIRICAL** | Its truth depends on facts about institutions and behavior. Formalizing it would formalize a model, not settle the claim |
| **REFUTED / DISSOLVED** | Modern rigorous economics, or the source's own text, defeats it — with the defeat named |
| **BLOCKED** | We know the statement; the library we pin cannot express or prove it yet, and we say which missing piece |

---

## 1. Capital, interest, and the structure of production

| Claim | Source | Label | What we actually know |
|---|---|---|---|
| Cheap credit re-ranks projects so that the winner is one the economy's physical savings cannot finish | Mises, *Human Action* ch. XX §6 | **PROVED HERE, with a correction of our own framing** | `Econ/Structure.lean`. Present value of the two-stage blueprint is `(2−R)/R²`, it beats the one-stage blueprint exactly when `R < 2`, and the crossing is unique. But adversarial review found the ranking flip survives when savings are doubled and both blueprints are affordable, so the flip is a fact about discounting and **not** a feasibility fact; `ranking_flip_needs_no_shortfall` records that, and the step to a boom needs a credit premise the file states as a parameter (`credit_enlarges_menu_iff_shortfall_exists`, `no_credit_no_gap`) rather than deriving. Confine a builder to finishable plans and no rate can hurt him |
| The master-builder simile, taken as Mises's own mechanism | Mises, same passage, and the paragraph following it, printed p. 558 | **OUR MODEL DIVERGES FROM THE SOURCE IN THREE WAYS, stated in the file header** | (i) Mises's mechanism is an *overestimation* of an available stock — "deluded by the cheap money, they act as if `r + p₁ + p₂ + p₃ + p₄` were available... They outbid one another in competing for a share of a supply of capital goods which is insufficient for the realization of their overambitious plans" — so a cheap-money-drives-error channel is genuinely his, but the impossibility he asserts belongs to the **sum** of individually sound plans, contended over by many planners, and no threshold value of the rate appears anywhere in the passage; our file stipulates the fund as one agent's constraint and derives a selection threshold, which is a different object; (ii) he states flatly that at the turning point raw materials and half-finished goods "are not lacking... offered in such quantities as to make their prices drop sharply", whereas our bust is a physical shortage of the input good, so as a model of the turning point ours predicts the opposite of his; (iii) his subject is the entrepreneurial class in aggregate and the coordination failure needs complementarity, which one builder and two blueprints cannot express. What survives is the *ex ante* plan-arithmetic claim. **Do not describe `Econ/Structure.lean` as a formalization of the Austrian business-cycle theory** |
| The boom is *not* overinvestment | Mises, same passage: "our master-builder's fault was not overinvestment, but an inappropriate employment of the means at his disposal" | **PROVED HERE** (`Econ/Shape.lean`), and **NOT statable in `Econ/Structure.lean`** | Adversarial review of `Structure.lean` proved the objection: its feasibility predicate is one sum against one lump stock, so equal totals are equally feasible by construction — the reduction of shape to quantity that Mises refuses. `Econ/Shape.lean` adds the missing object (a dated supply, feasibility at every prefix) and proves both halves: `shape_matters` gives two plans with identical totals, one executable and one not, and `lump_cannot_see_shape` proves that *any* total-only test gives equal totals equal fates. So the distinction is not a patch we forgot to apply to the earlier file; it is unexpressible there. No credit, no rate, no actor appears — the file is about quantity versus shape |
| Malinvestment is a shape problem, not a quantity problem | Mises, same passage; the vocabulary is his, the prefix constraint is ours | **PROVED HERE, as a feasibility result only** | `Econ/Shape.lean` (5 declarations, `[propext, Classical.choice, Quot.sound]`). Two stages is the whole phenomenon. What the file does *not* buy: any account of why an actor chose the unexecutable plan. Mises asserts complementarity of stages rather than giving the arithmetic, so the dated-supply model is our object standing next to his sentence, not a transcription of it |
| Interest is a premium on present over future goods, and the premium across maturities has no arbitrage chains | Böhm-Bawerk, *Positive Theory of Capital* p. 280 | **PROVABLE, NOT YET DONE** | The clean modern form is an iff: no arbitrage chain across dates ⟺ the term structure is `agio(t) = (1+r)ᵗ − 1`. Exponential-discounting characterization, provable with `pow_add`-level tools. This is the most elegant thing in the *Positive Theory* and it is not what it is usually remembered for |
| A higher marginal product of more roundabout methods, plus a positive interest rate, picks the roundabout method | Böhm-Bawerk | **REFUTED / DISSOLVED** | Its own machinery breaks: with heterogeneous techniques, the technique chosen at the *higher* interest rate can have the *longer* average period of production. We have that reversal as proved facts in `Econ/Reswitching.lean` (`duration_first_switch`, `duration_second_switch`). Böhm-Bawerk defines the average period himself, as cost-weighted waiting, so the refutation is internal |
| The rate of interest and the average period of production move together | Böhm-Bawerk; Wicksell's average period | **REFUTED HERE** | Same two declarations. This is the Cambridge critique, and it lands inside a file that started as a Ricardo project |
| Credit expansion requires *continuously increasing* injections to keep a given capital structure going | Hayek, *Prices and Production* pp. 149–152 | **PROVABLE, NOT YET DONE** | A recurrence with constant coefficients; the closed form is a geometric sum, which the pinned library has (`geom_sum_mul`). Hayek's own disclaimer that the outcome is not inevitable goes in the same docstring — see §5 on traps |
| At any moment there is a maximum rate at which saving can fall off without disrupting processes already begun | Hayek, *Prices and Production* pp. 136–139 | **PROVABLE, NOT YET DONE** | Crisp iff-threshold over a finite completion schedule. Also the only non-circular definition of "top-heavy": an unfinished structure, not a big number |
| Durable capital: net return equals the interest rate times capital value | Böhm-Bawerk p. 344 | **IDENTITY** | Asset-pricing identity, not an Austrian insight. Formalizing it is housekeeping that prevents the previous two rows being misread |
| Subsistence fund for `n` periods of roundaboutness costs `(n+1)/2` times the wage bill | Böhm-Bawerk p. 426 | **IDENTITY** | Arithmetic series. It is where "the economy must have a stock of wage goods" becomes a constraint rather than a slogan |

## 2. Money

| Claim | Source | Label | What we actually know |
|---|---|---|---|
| Barter, defined as acceptance only for direct use, contains no medium of exchange | Implicit in every commodity-money discussion | **PROVED HERE** | `Econ/Medium.lean`. Three declarations, and they are definitions doing work, so we label them as such rather than as a discovery about gold |
| Money's value is explained by today's demand plus the *value it had yesterday* — the regression theorem | Mises, *The Theory of Money and Credit* | **PROVABLE, NOT YET DONE, and we expect a partial refutation** | The claim splits. Half of it is a selection rule (definitional). The other half — that the regression terminates — is asserted, never proved, and there is a live literature with the opposite construction (Kiyotaki–Wright's own model has equilibria with no barter ancestor; `Money Is Memory` gives the same lesson in a different idiom). We would formalize the split, which is a refinement of Mises, not a defence |
| Money-substitutes (fiduciary media) must be counted as claims, not as goods, and over-issued receipts are distinguishable from receipts | Mises TMC pp. 91–92, 133–134; Rothbard, *The Mystery of Banking* | **IDENTITY** | An aggregation identity with an explicit convention about who holds what. Boring, and load-bearing: every downstream price claim in that tradition rests on getting it right |
| The money multiplier is `1 / reserve requirement`, so the central bank determines the quantity of money | Rothbard, *The Mystery of Banking* ch. 9 | **REFUTED / DISSOLVED — with the arithmetic saved** | Rothbard's *inequality* is correct: if `ρ·D ≤ R` then `D ≤ R/ρ`. What is false is the causal direction and the exogeneity of `R`, which the Bank of England's own 2014 quarterly review states flatly ("neither are reserves a binding constraint on lending, nor does the central bank fix the amount of reserves"). The right formalization is about which hypothesis fails, which is a theorem, rather than an argument about who lied |
| Fractional-reserve banking is fraudulent because a bank could not meet all its on-demand claims | Rothbard, *The Case Against the Fed* | **PARTLY FORMALIZABLE: the arithmetic is a pigeonhole principle; the verdict is a premise about the contract** | That claims exceeding a fund cannot all be honored is a counting fact. Whether that is *fraud* depends entirely on whether the deposit is a bailment or a loan, which Rothbard says openly ("Legally, the entire transaction is not a loan but a bailment"). Formalizing it means making the contract characterization a named hypothesis, which exposes the argument as resting on a legal premise. That is more useful than either denouncing or endorsing it |
| The fewer banks there are, and the broader each one's clientele, the more room each has to over-issue | Rothbard, *The Mystery of Banking* ch. 8 | **PROVABLE, NOT YET DONE** | A finite payments graph with outflow shares. `decide`-able at small sizes, axiom-free, and the closest thing in Rothbard's monetary work to a real combinatorial theorem |
| Under a commodity standard the money supply cannot contract; under fractional reserves it can | Rothbard | **EMPIRICAL** | Rests on durability of the stock versus conditionality of a claim. And the historical record of commodity standards is price-level revolutions — sixteenth-century silver, California gold — so the stability comparison is not obviously in the commodity standard's favour at all |

## 3. Value, and what a "good" is

| Claim | Source | Label | What we actually know |
|---|---|---|---|
| A thing has goods-character only if all four of these hold: a need, properties causally connected to satisfying it, knowledge of that connection, and command of the thing | Menger, *Principles* ch. I §3 | **IDENTITY, plus a real open question that is ours** | Transcribing the conjunction proves nothing. The interesting question is whether the four are *independent*: condition 3 presupposes condition 2, so the list is not minimal, and an independence/entailment analysis would sharpen Menger rather than repeat him |
| Goods-character is not a property of a thing but a relation between things and people | Menger, ch. I, footnote to §3 | **IDENTITY** | A typing decision: goods as a structure carrying a subject and a state of knowledge. Formalizing it forecloses a whole class of objectivist-vs-subjectivist confusion |
| The value of a unit of a stock equals the value of the least important use it is put to | Menger, *Principles* ch. II–III | **PROVABLE, NOT YET DONE** | An ordinal order-statistic lemma: value of the stock is determined by the minimum over its uses, given a greedy assignment. Needs `Finset.max'`-style machinery the library has. Note carefully: Menger is ordinal over units of a single good, and his numbers 10..4 are rank labels, not utilities. Encoding him with a differentiable utility function formalizes Samuelson's integration of marginalism, not Menger |
| Only scarce goods have value; a free good has value zero | Menger pp. 116–118 | **PROVABLE, NOT YET DONE** | Corollary of the two rows above plus a scarcity threshold. Note Menger places the equality case inconsistently between two formulations (pp. 109 and 116) — we would disclose that rather than pick the tidy one |
| In bilateral exchange the price lies strictly between the two parties' valuations ("above 80 and below 100") | Menger pp. 194–195 | **PROVABLE, NOT YET DONE** | An iff theorem on an open interval, with the endpoint and indeterminacy analysis attached. Modern counterpart is the two-agent core, which is the same statement |
| The value of a productive input is imputed backwards from the expected value of its product, "always and without exception" | Menger p. 150 | **REFUTED / DISSOLVED as stated** | "Always" fails without a determinacy hypothesis: with joint production and substitutable inputs the imputation has no unique solution, which is the Sraffian point. Formalizing the *conditional* version, with exactly the hypothesis it needs, is a genuine improvement on the source |
| Complementary inputs require simultaneous equations to price, and their contributions exactly exhaust the product's value | Wieser, *Natural Value* Book III | **PROVABLE, NOT YET DONE** | Wieser writes a literal 3×3 linear system with a solution. Exhaustion is bookkeeping *given* solvability; the load-bearing, refutable claim is solvability. This is the best extraction we found in the whole marginal-utility literature, and the modern counterparts (input-output duality, linear-programming dual prices) confirm the framing while taking the credit |
| Naive loss-imputation double-counts with complements: summing each factor's loss can exceed the actual return | Wieser's critique of Menger, p. 85 | **PROVABLE, NOT YET DONE** | Two-factor counterexample where the two losses sum to 20 against a return of 10. Small, checkable, and it is exactly why imputation theory needed simultaneity |

## 4. Economic calculation under socialism

| Claim | Source | Label | What we actually know |
|---|---|---|---|
| Without a pricing mechanism there is no economic calculation | Mises, 1920 article, p. 25 | **PROVABLE, NOT YET DONE, in a sharper form than Mises gave it** | The real content is a *well-definedness* claim, not an incentive claim and not an information claim: a metric built on one factor (labetime) ranks plans correctly **if and only if** that factor is the only binding constraint. That is a theorem about linear programs with a clean statement and a clean counterexample — Mises's own P/Q example is the counterexample. This is the single most valuable thing the calculation literature contains, and it has nothing to do with incentives |
| Therefore there can be no calculation without *private ownership of the means of production* | Often quoted as Mises; it is actually **Salerno's 1990 postscript** | **REFUTED / DISSOLVED** | The mechanism-results of mechanism design are the rigorous counterpart, and none of them contains an ownership hypothesis. Notably, the information-complexity results closest to Hayek's own — the ones in `Econ/Prices.lean` — also have no ownership hypothesis. You cannot get "therefore private property" from a theorem about message spaces. The gap between Mises's pricing-mechanism claim (sharp) and the ownership conclusion (unearned) is the most consequential slippage in this whole literature |

## 5. Knowledge, competition, and prices

| Claim | Source | Label | What we actually know |
|---|---|---|---|
| The economic problem is not allocating given things but discovering who knows what | Hayek, *Use of Knowledge in Society* | **DISSOLVED as a theorem, meaningful as a modeling requirement** | Our `Econ/Prices.lean` formalizes exactly the version of this that is provable: any protocol that always reaches efficient allocations admits a price interpretation. See the next row for what that does *not* buy |
| Prices economize on knowledge — a few pointers suffice | Hayek, pp. 85–86; the standard popular reading of `Econ/Prices.lean` | **OUR OWN FILE DOES NOT SUPPORT THIS** | This is the finding we least expected and the one we are most confident in. Our characterization is about the *form* of necessary messages, and it is silent on their **size**: the witness it constructs carries personalized prices per agent, per allocation, per message. It bounds the cost of *verifying* an allocation, not of *discovering* one, and Hayek's claim is explicitly about discovery by trial and error. His own assumption — one price per good, everyone facing the same numbers — is precisely the collapse our file exists to refuse. **Do not cite this repository as vindicating Hayek's essay.** Nothing here refutes Hayek; the point is narrower and harder to say out loud: the theorem people reach for to support him does not, on inspection, speak to his sentence |
| Equilibrium means the mutual compatibility of plans, not a state of the world | Hayek, *Economics and Knowledge* | **PROVABLE, NOT YET DONE** | The intersection of per-agent rational-plan sets is nonempty. Once written, it makes the real question visible: compatibility relative to *whose* expectations, which is the whole point of the essay and is not in any textbook formalization we can find |
| Competition is a discovery procedure; the assumption of given data is a statement about what would happen if the data were given | Hayek, *The Meaning of Competition* | **EMPIRICAL / METHODOLOGICAL** | A claim about what a model's assumptions mean. It can be illustrated — our `directRevelation` protocol is the exhibit of "if everyone knew everything, no message would be needed" — but not proved |

## 6. Praxeology: the method claim

| Claim | Source | Label | What we actually know |
|---|---|---|---|
| Human action is purposeful behavior, and economic theory deduces from this axioms | Mises; Rothbard, *Man, Economy, and State* ch. 1 | **IDENTITY, and the interesting part is what does NOT follow** | The axioms, written down honestly, are mutually consistent and *silent about comparisons between bundles of goods*. That silence is not a flaw in the formalization; it is the finding. Everything the school derives from the action axiom needs an extra premise, and the premises are where the argument is |
| The demand curve must slope downward, demonstrated apodictically from the action axiom, with no counterexample possible | Rothbard, *MES* ch. 2, printed p. 120 (and the demurrer at pp. 124–125) | **PROVED FOR ONE UNIT, REFUTED FOR TWO — `Econ/Demand.lean`** | His sentence is "as the price decreases, the quantity demanded must always either remain the same or increase, never decrease", and he then brings in the law of marginal utility to "reinforce the aforementioned rule" once more than one unit may be demanded. Formalized with an ordinal ranking and exactly one behavioural axiom (`money_mono`: strictly more money left over at the same quantity is strictly better), the rule **holds** for a single purchasable unit and needs no value scale, no continuity, no convexity and no marginal utility — the mechanism is that "buy and keep the change" at the low price and "keep everything" at the high price are both always on the table, so buying only when expensive is a ranking cycle (`one_unit_law_of_demand`, `one_unit_law_of_demand'_exists`). For two units it is **false**, and the counterexample satisfies the monotonicity axiom in every row and is discharged by `decide` (`giffen_monotone`, `giffen_demand_rises`: income 6, prices 2 and 3, one unit bought at 2 and two at 3). What breaks the argument is that the second leg of the circle stops being affordable (`giffen_cycle_leg_missing`) — a fact about the budget set, not about marginal utility, so the premise he named is not the premise that closes the gap. Note the popular sentence "the demand curve can never run up and to the right" gets **zero** hits in that text and must not be quoted as his |
| Utility is ordinal; arithmetical operations on values are meaningless; "intensive magnitude" | Mises; and the Mises–Samuelson exchange | **PROVED ELSEWHERE, formalizable here** | Mises's core claim — that sums, differences and ratios of utility are not well-defined functionals of a preference — is *valid and sound*, and it is exactly what Samuelson's 1939 note proves, sixty years of rivalry notwithstanding. The inference Mises and Rothbard draw from it, against interpersonal comparison and welfare arithmetic, does **not** follow without an extra operationalist premise about meaningfulness that Mises's own method would reject. Formalizing this gives the rarest thing in this literature: a result where the Austrian is right, the neoclassical textbook is sloppy, and the Austrians' *conclusion* still does not follow |
| Time preference is an axiom of action | Mises, *Human Action* p. 481 | **EMPIRICAL, and unfalsifiable as framed** | It is asserted in a form that cannot be contradicted, which is why it is not a theorem candidate. Note the irony given the row above: the school that polices measurement rules asserts an unmeasurable primitive |

## 7. Two traps that will bite anyone citing this tradition

These are the mistakes a hostile reader is looking for, and we would rather name them
ourselves.

1. **Attribution errors that are already folklore.** The master-builder simile is cited to
   *The Theory of Money and Credit*, in which the word "brick" appears **zero** times and
   "builder" zero times, counted in 1,140,298 extracted characters. It is in *Human
   Action* (1949), and the enumeration of bricks, wood, glass and shingles is **Robert P.
   Murphy's**, in a 2021 companion, not Mises's. The "no calculation without private
   ownership" sentence is **Salerno's 1990 postscript**, not Mises. Menger's translator is
   **Dingwall & Hoselitz**, not "Sayrs". The phrase "marginal pairs" is **Hayek's
   introduction**, not Menger. Hayek's "net change" does not occur anywhere in *Use of
   Knowledge* or in *Individualism and Economic Order*. The exploitation-refutation
   "zero-sum exchange" slogan appears in neither the English nor the German Böhm-Bawerk
   corpus including the 1884 first edition. None of these are attacks on the theory; they
   are the cost of citing from memory.
2. **Figures are not arguments.** The Hayekian triangle was introduced as "a schematic
   representation" with linearity explicitly disclaimed, and its arithmetic is credited in
   the text to Hansen and Tout; the numbered theses Hayek answers are theirs. Formalizing a
   diagram gives you a theorem about the diagram.

---

## What we expect to find, and why that is the point

Reading the sources rather than the fights produced three surprises worth stating
outright, because they are the honest summary of the project's direction.

The Austrian claims that survive formalization best are **not** the famous ones. The
calculation argument survives as a theorem about when a one-factor metric ranks plans
correctly, which is sharp and true and needs no ownership premise. Menger's marginal
theory survives as ordinal combinatorics. Böhm-Bawerk's time-premium survives as an
exponential term structure with no arbitrage chains. Meanwhile the claims the tradition
is *known* for — the inevitable boom, the downward-sloping demand curve as an apodictic
truth, prices economizing on knowledge — either need premises their authors never stated,
or come out false, or turn out to be claims about verification rather than discovery. The
demand curve is the cleanest case, because the verdict is not simply negative: proved for a
single purchasable unit from one axiom, and false the moment a buyer may buy two. The
theorem is real; its domain is smaller than the claim, and the premise that fixes the domain
is not the one its author offered.

And the two halves of the twentieth-century argument are less far apart than either side
says. Mises's ordinalism is right and the textbook treatment of cardinal utility is
careless; Samuelson proved Mises's point in 1939. Hayek's protocol claim is right in form
and provably silent in size. The interest-rate mechanism that the Austrians cared about
breaks on reswitching, which is a Cambridge-weapons result, and we found it *inside* our
own Ricardo file rather than by going looking for a fight.

That is what we mean by removing debate rather than joining it: the disagreements that
survive being written down precisely are worth having, and most of the ones that people
actually have do not survive being written down at all.
