# Citation & claim ledger

Rules this file enforces:

* **No citation enters the paper for content unless its status is `PRIMARY OPENED`.** A citation is a claim about a document; check the document.
* Every row records **who verified it and how**. `SELF` = verified by me at the prompt, output pasted or greppable below. `WAVE` = verified by a dispatched read-only reviewer whose method is recorded; treat as inherited evidence, re-check before a submission depends on it.
* Retractions stay in the file forever, under Corrections, with the evidence that killed them.

Provenance of the underlying text: Nisan–Segal full text cached at
`~/.hermes/cache/web/web.stanford.edu-78fb8d580c.md` (author-hosted PDF at `web.stanford.edu/~isegal/prices.pdf`, 100,367 chars extracted). **Extraction caveat:** the markdown converter drops math glyphs (Greek letters, brackets, `≤`, `Σ`, primes) as control characters. Prose quotes below are verbatim; **formulas are reconstructions** and every one is marked ⚠. Re-verify formulas against the typeset PDF before encoding them in Lean.

---

## 1. Ledger

| Source | Used for | Status | Verified how |
|---|---|---|---|
| **Ricardo, D. (1817), *On the Principles of Political Economy and Taxation*, ch. VII "On Foreign Trade"** | every coefficient in `Econ/Ricardo.lean` (`ricardo_ca`, `ricardo_reallocation`, `mutualUnattainability`'s instantiation) and the README claim that these are the text's own numbers | **TEXT OPENED VIA MIRROR** — Marxists Internet Archive HTML of the 1817 text, 41,730 chars, cached at `~/.hermes/cache/web/www.marxists.org-6570f86f43.md`. Verbatim: "to produce the cloth may require the labour of 100 men for one year; and if she attempted to make the wine, it might require the labour of 120 men for the same time"; "To produce the wine in Portugal, might require only the labour of 80 men for one year, and to produce the cloth in the same country, might require the labour of 90 men for the same time." This is a mirror of the primary, not a scan of the 1817 edition: do not quote page numbers from it | SELF (fetched and grepped for "90 men", 2026-12-03) |
| **Fratini, S. (2018), "A note on re-switching and the neo-Austrian concept of the average period of production", MPRA Paper 87306 (June 2018)** | eq. (5) = our `unitCost` (compound interest, dated labour); eq. (3) = our `simpleCost`; footnote 6 = the coefficient pairs (2,7,1) and (8,2,2) in `reswitching` | **PRIMARY OPENED** (open access; opened 2026-12-02, see `docs/ledger.md` "Source"). His own attributions of similar examples to Samuelson (1966, p. 569) and Harcourt (1972, pp. 151–52) are **NOT OPENED**, so we cite Fratini for the example and never cite those two through him | SELF (ledger row) + SELF (backfill, 2026-12-03) |
| **Mises, L. von (1949), *Human Action*, ch. XX "Interest, Credit Expansion, and the Trade Cycle", §6 "The Gross Market Rate of Interest as Affected by Inflation and Credit Expansion"**, printed p. 557 | the master-builder passage: the exact content of the "bricks" claim we intend to formalize, and the sentence that says the claim is **malinvestment, not overinvestment** | **PRIMARY OPENED (OCR text of a printed edition).** Internet Archive item `humanaction_201909`, file `Human Action_djvu.txt` (2,559,825 chars), cached locally; found by grep `master builder`, locator read off the page running head "Interest, Credit Expansion, the Trade Cycle 557" plus the section heading three pages back. **Cite chapter and section, not page**: an OCR scan's pagination is not a critical edition's | SELF (fetched + grepped, 2026-12-03) |
| **Mises, L. von, *The Theory of Money and Credit*** (Mises Institute 2nd English ed., cdn.mises.org PDF, 25,961,163 B → `pdftotext` → 1,140,298 chars) | tested specifically as the *source* of the bricks analogy, because that is the attribution in circulation | **PRIMARY OPENED, and the analogy is NOT IN IT.** Case-insensitive grep: **0 occurrences of "brick", 0 of "builder"**. The simile is from *Human Action* ch. XX. Fourth phantom killed before it reached a file | SELF (fetched + grepped, 2026-12-03) |
| **Murphy, R.P. (2021), *Understanding Money Mechanics*, Mises Institute, ch. 8 "Ludwig von Mises's 'Circulation Credit Theory of the Trade Cycle'", pp. 106–112** | the "bricks, wood, glass, shingles" telling and the overinvestment/malinvestment framing we are formalizing against | **SECONDARY, OPENED, and openly licensed** (title page verified: "By Robert P. Murphy", published 2021, **CC BY 4.0** — so it is quotable). Murphy himself attributes the analogy to Mises and cites *Human Action* p. 536 for "originary interest" in the same chapter | SELF (fetched cdn.mises.org PDF + `pdftotext` + grep "brick", 2026-12-03) |
| **Nisan, N. & Segal, I. (2006), "The communication requirements of efficient allocations and supporting prices", *J. Econ. Theory* 129(1): 192–224**, DOI 10.1016/j.jet.2004.10.007 | Def 1 (nondeterministic protocol), Def 2 (price equilibrium), Prop 1 (the iff), Prop 2 + Cor 1 (bit branch), Prop 5 (dimension branch) | **PRIMARY OPENED** (author PDF, cached; Crossref record confirms title/vol/pages/DOI) | SELF (Crossref pull 2026-12-02) + SELF (greps below) + WAVE (statement inventory, §3) |
| **Kiyotaki, N. & Wright, R. (1989), "On Money as a Medium of Exchange", *J. Polit. Economy* 97(4), August 1989, 927–954**, DOI 10.1086/261634 | Phase 3b: the three-good/three-type environment, `τᵢ(j,k)` strategies, the eight acceptance profiles, Theorems 1–3 | **BIBLIOGRAPHIC PRIMARY; full text READ from a third-party copy of the JSTOR typeset pages** (SciSpace aggregator). Publisher full text is paywalled; OpenAlex reports no authorized OA copy. **Transcribe equations only after a check against the publisher PDF** (two OCR-suspect spots flagged in §4) | SELF (Crossref pull) + WAVE (read 73,377-char copy, quoted with section locators) |
| Mount, K. & Reiter, S. (1974), "The informational size of message spaces", *J. Econ. Theory* 8(2): 161–192, DOI 10.1016/0022-0531(74)90012-X | the continuous-communication/dimension tradition we contrast with; **also an erratum in our main source (see Corrections C5)** | **BIBLIOGRAPHIC PRIMARY OPENED** (Crossref); content not read | SELF (Crossref pull) |
| Jordan, J.S. (1982), "The competitive allocation process is informationally efficient uniquely", *J. Econ. Theory* 28(1): 1–18, DOI 10.1016/0022-0531(82)90088-6 | the "uniquely informationally efficient" claim, which is Jordan's title, not anyone's paraphrase | BIBLIOGRAPHIC PRIMARY OPENED; content not read | SELF (Crossref pull) |
| Hurwicz, L. (1977), "Optimality and informational efficiency in resource allocation processes", in Arrow & Hurwicz (eds.), *Studies in Resource Allocation Processes*, Cambridge UP, pp. 393–460, DOI 10.1017/CBO9780511752940.014 | the calculation-debate framing | BIBLIOGRAPHIC ONLY (publisher records via WAVE: Cambridge Core + Crossref chapter + RePEc); content not opened | WAVE |
| Mas-Colell, E. (1980), "The price equilibrium existence problem in microeconomic theories", *Q. J. Econ.* 94: 625–641 | origin of the personalized-price equilibrium concept (cited as [32] in N–S's list, where it appears as "…decentralization in the pure theory of public goods, Quart. J. Econ. 94 (1980) 625–641") | **NOT OPENED.** Note: N–S's own entry for [32] looks garbled (title from Mas-Colell's 1982 Econometrica paper, volume/pages from the 1980 QJE one). Resolve before citing | WAVE (reference-list read) + SELF (grep of [32] in cached text) |
| Parkes, D.C. (2001/2002) — cited by N–S as [36] "ibundle: an efficient ascending price bundle tendering mechanism" and, in a footnote to Prop 1, as [37] with "A similar result is established by Parkes, but only for a restricted communication language" | scoping what is *not* our novelty: the restricted-language version of the iff | **NOT OPENED — and the footnote's [37] must be identified from the printed reference list before we cite it.** Our cached copy shows [36] as the ibundle paper; whether [37] is Parkes-2002 or something else is unverified | WAVE + SELF (grep) |
| Kelandis-Papadaki? / Walker (1996)? — N–S cite `Walker [48]` for "locally threaded" message correspondences | the continuity restriction that rules out dimension smuggling (their §2.3) | **NOT OPENED**; needed if we contrast against the dimension tradition at all | WAVE |
| **mathlib pinned tree** (ours, `.lake/packages/mathlib/Mathlib`, toolchain `leanprover/lean4:v4.36.0`, mathlib snapshot carrying `@deprecated (since := "2026-07-…")` tags) | all gap claims and all API names | **PRIMARY OPENED** — local greps, §5 | SELF |
| `github.com/geometrikz/econlib` @ HEAD `6d02511a` (file added in `c40144b5`, 2026-11-23) | the novelty boundary for money: their `EconLean/Macro/MoneySearch/KiyotakiWright.lean` is 7,953 bytes, 8 theorems, 4 defs, **zero occurrences of "1989", "medium of exchange", "fundamental", "speculative", "tau", "three commodities"** — it formalizes **Kiyotaki–Wright (1993, AER)** continuous-time fiat search, not the 1989 emergence model | **PRIMARY OPENED** (raw file fetched and token-counted by me) | SELF |
| `github.com/gametheoryinlean/EconCSLib` @ `7cf3a05abbad108bdda61e018444aa58995e47cc` | novelty: 848 blobs (220 `.lean`), **no `Econ/` directory at all**, zero paths matching money/medium/kiyo/wright/menger/numera/nisan/segal; `OpenProblem/New/Complexity/Communication.lean` is definitions only (0 theorems) | PRIMARY OPENED (GitHub API tree + full-text grep) | WAVE |
| `facebookresearch/atlas-lean` @ `60562ef0…` (pushed 2026-12-03) | **our nearest competitor**: `MathlibExt/GameTheory/MechanismDesign/TaxationPrinciple.lean` (Nisan 2007 Prop 9.27: truthful ⟺ outcome-contingent prices), `Domains/Economics/FirstWelfare.lean` (FWT proved), `SecondWelfareTheorem.lean` (630 lines, `exists_isQuasiSupportingPrice`), `MathlibExt/Computability/CommunicationComplexity/` (Yao minimax, disjointness) — 0 sorries reported, CI-gated | PRIMARY OPENED at commit level (directory listings + repo-scoped code search); we have **not** read their proofs. Read them before writing related work | WAVE |
| `cslib-community/cslib-frontier`, `matheconlib/matheconlib` (`Mechanism/CyclicMonotonicity.lean` = Rochet's theorem; `Competition/SupportingPrice.lean`; `GeneralEquilibrium/PureExchange/Existence.lean`), `math-xmum/gametheory` (Myerson.lean has 3 sorries), Isabelle AFP `First_Welfare_Theorem`, Isabelle auction lineage (arXiv:1303.4193, 1406.0774, 1412.0542, ACM EC 2015), `kernelchecked/lean-economics` (`GrossmanStiglitz.lean`) | the "prices support efficiency" neighbourhood we must differentiate from | WAVE (tree/file level, commits recorded in the wave report) | WAVE |
| Menger (1892), *Economic Journal* 2:239–254; Radford (1945), *Economica* 12:189–201; Graeber (2011); Mises (1912/1920); Hayek (1945), *AER* 35:519–530 | money-history framing; Hayek is cited in N–S's introduction (their [15]) for prices summarizing knowledge | **ALL NOT OPENED.** Until opened, they may appear in the paper only as framing we do not rest a claim on | — |
| Wicksell (1911/1967), p. 15 — quoted *inside* Kiyotaki–Wright as the definition of a medium of exchange ("an object which is taken in exchange, not for its own account…") | our definition of "medium of exchange" | QUOTED-BY-SECONDARY only. Prefer quoting K–W's use of it, and say so | WAVE |

---

## 2. Nisan–Segal: statements we will formalize, verbatim

Locators are printed page numbers of *JET* 129. ⚠ = formula reconstructed from the lossy extraction.

**Definition 1 (§2.2, p. 197) — nondeterministic communication protocol.** "A nondeterministic communication protocol is a triple Γ = ⟨M, 𝓜, h⟩, where M is the message set, 𝓜: U ⇒ M is the message correspondence, and h: M → K is the outcome function, and the message correspondence 𝓜 has the following properties: *Existence*: 𝓜(u) ≠ ∅ for all u ∈ U; *Privacy Preservation*: 𝓜(u) = ∩ᵢ 𝓜ᵢ(uᵢ) for all u ∈ U, where 𝓜ᵢ: Uᵢ ⇒ M for all i ∈ N. Protocol Γ **realizes** allocation rule F: U ⇒ K if h(𝓜(u)) ⊂ F(u) for all u ∈ U."
> Consequence for us: the protocols of the lower bounds are **oracle/verification** protocols, the most adversary-generous model available. p. 197: "any lower bound on the communication requirements of nondeterministic protocols applies to deterministic protocols as a particular case." Our `Protocol`/`accepted`/`realizesEfficient` in `drafts/PricesNecessary.lean` already match this shape.

**Definition 2 (§3, p. 199) — price equilibrium.** "A pair (p, k) ∈ ℝ^{NK} × K, where k ∈ K is the proposed allocation and p ∈ ℝ^{NK} is a list of personalized allocation prices, is a price equilibrium in state u ∈ U if it satisfies the following inequalities: ⚠ [uᵢkᵢ − pᵢₖ ≥ uᵢk′ᵢ − pᵢₖ′ for all i ∈ N, k′ ∈ K] (1); ⚠ [Σᵢ pᵢₖ ≥ Σᵢ pᵢₖ′ for all k′ ∈ K] (2)." Their gloss, verbatim: "Eq. (1) says that the proposed allocation maximizes each agent's utility net of the announced prices. Eq. (2) can be interpreted as requiring that the proposed allocation maximize the designer's revenue given the announced prices."
> Our `PriceEquilibrium` matches. ⚠ The subscript placement of `k` vs `kᵢ` in (1) is not recoverable from the extraction; check the PDF.

**Proposition 1 (§3, p. 200).** "Communication protocol Γ = ⟨M, 𝓜, h⟩ realizes the efficient allocation rule F* **if and only if** there exists an assignment p: M → ℝ^{NK} of prices to messages such that protocol ⟨M, 𝓜, (p, h)⟩ realizes the price equilibrium correspondence E." Footnote: "A similar result is established by Parkes [37], but only for a restricted communication language."
> **This is Paper A's target theorem.** No convexity, no monotonicity, no topological assumption. Our `firstWelfare_of_priceEquilibrium` is the "if" side already compiling.

**Proposition 2 (§4, p. 203).** "In a normalized allocation problem, if U* is a finite set, then any efficient protocol transmits at least log|U*| bits, and otherwise the dimension of its message space is at least dimU*." Hypotheses: Definition 3 normalization (p. 202), U* = {u ∈ U : F*(u) = K} (p. 202), Lemma 1 (distinct states in U* have disjoint price-equilibrium sets, p. 203).

**Corollary 1 (§4, p. 204), N = 2 case.** "Suppose that in a normalized allocation problem with N = 2, for each u₁ ∈ U₁ there exists a 'dual utility' u₂ ∈ U₂ such that u₁ₖ + u₂ₖ does not depend on k. Then, if U₁ is a finite set, any efficient protocol transmits at least log|U₁| bits, and otherwise the dimension of its message space is at least dimU₁."

**Proposition 5 (§6, p. 209) — the `2^L − 1` result, as actually stated.** "In the combinatorial allocation problem with general valuations, the **dimension of the message space** in any efficient protocol is at least dimV_gen = 2^L − 1." Companion prose, p. 209: "the communication burden of efficiency is at least as large as a full description of one agent's valuations… A more general upper bound is given by (N−1)(2^L − 1) numbers (all agents but one fully reveal their valuations), but the exact communication burden for N > 2 remains an open problem."

**The bit branch on a finite valuation class, which is what we can actually check.** §7 p. 211, verbatim: "the discretized problem (in which the agents' valuations for all bundles are either 0 or 1). Corollary 1 implies that any efficient protocol for the discretized problem transmits at least log |V¹_gen| bits." Their valuation class hypotheses (§6, p. 208–209): No externalities; Normalization v(∅)=0; Monotonicity; Boundedness; and the dual used to fire Corollary 1 is ⚠ "ṽ(S) = v(L) − v(L∖S) for all S ⊂ L" (eq. (4), p. 209), with "Since v ∈ V_gen implies that ṽ ∈ V_gen, Corollary 1 yields".

**Measure of burden (§2.3, pp. 198–199).** Discrete = worst-case bits (= log|M| for a nondeterministic protocol). Continuous = "the dimension of the oracle's message space M"; footnote 8 permits Hausdorff, box-counting or packing dimension ("this would not affect the results in this paper").

**"All monotone prices must be used" is not a numbered theorem.** It appears in the Abstract (p. 192), Introduction (p. 194) and Conclusion (p. 220): "efficient communication must name (at least) one price for each of the 2^L − 1 possible bundles… We demonstrate that all possible monotonic price vectors must be used". Its formal carriers are Lemma 1 + Proposition 5. **Do not write a Lean theorem claiming to be that sentence.**

---

## 3. Corrections

**C1 — retracted 2026-12-02 (SELF, Crossref): our source's title.** I had been calling the paper "The Communication Requirements of Efficient Prices" and, once, "The interactive communication complexity of public allocation". The real title is **"The communication requirements of efficient allocations and supporting prices."** Both of my versions are wrong; the second is unattested anywhere. Third phantom produced by this project.

**C2 — retracted 2026-12-02 (SELF, Crossref): Kiyotaki–Wright issue and DOI.** My notes had *JPE* 97(5), October 1989, DOI 10.1086/261640. Correct: **97(4), August 1989, 927–954, DOI 10.1086/261634**. The DOI I carried resolves to a different article, "An Efficiency-Wage Theory of the Weather" (same issue, pp. 999–1001) — which is the cleanest possible demonstration of why unverified identifiers don't get reused.

**C3 — retracted 2026-12-02 (SELF, grep): the Maskin-in-Feiwel citation.** I carried a reference "L. Maskin, 'Maskin on mechanism design and optimal resource allocation', in Feiwel (ed.), *Hurwicz and Mechanism Design*, Macmillan 1982, 84–102" from an earlier reviewer's account of Nisan–Segal's reference list. **The string "Maskin" does not occur anywhere in the 100,367-character cached full text**, the wave reviewer found no Maskin entry in the Crossref-deposited reference list, and the Feiwel volume returned no catalogue record at LC/DNB/Jisc/OpenAlex while Maskin's own CV lists no such chapter. The "informationally efficient uniquely" claim I wanted it for is the literal title of Jordan (1982), which is verified. Do not cite Feiwel-Maskin.

**C4 — retracted 2026-12-02 (SELF, Crossref): Hurwicz 1972 Bell Journal; Reiter "the economic rationing problem".** Neither was found in any primary record by the wave (Crossref holdings for the Bell Journal ISSN, RePEc author bibliographies for Hurwicz and Reiter, OpenAlex, catalogues); the Hurwicz 1972 item survives only in secondary citation lists. Not cited. Verified substitutes for the message-dimension lineage: Mount & Reiter 1974 (above), Reiter solo *JET* 8(3): 389–396, Chander *Econometrica* 51(4): 919–, Reichelstein & Reiter *Econometrica* 56(3): 661–692.

**C5 — erratum found IN our primary source (SELF, Crossref + SELF, grep of the cached reference list).** The published *JET* 129 reference list entry [35] reads, verbatim from our cached copy: "K. Mount, S. Reiter, The information size of message spaces, J. Econ. Theory 28 (1974) 1–18." Crossref: the article is **"The informational size of message spaces", *JET* 8(2) (1974), 161–192**. The published entry has the wrong title word *and* duplicates Jordan's volume and pages (and the same error is in the working draft). We cite the Crossref record. If we mention this at all, we mention it as a footnote, not as a gotcha.

**C6 — corrected count (SELF vs WAVE): EconCSLib size.** I reported "996 files"; the wave's API fetch at `7cf3a05` reports **848 blobs / 220 `.lean`** and **no `Econ/` directory at all**. My earlier figure probably counted tree entries including directories. The substantive claim survives untouched: there is no money, medium-of-exchange, or Nisan–Segal formalization there, and `Econ/MediumOfExchange.lean` does not exist.

**C7 — over-claim retired (WAVE + SELF): "mathlib has nothing on irreducible nonnegative matrices."** False as phrased. `LinearAlgebra/Matrix/Irreducible/Defs.lean:83` defines `Matrix.IsIrreducible` (nonnegativity + strong connectivity) and `IsPrimitive`, with `isIrreducible_iff_exists_pow_pos` at `:160`; `Analysis/Normed/Algebra/Spectrum.lean:81` defines `spectralRadius`. What is true, and what we may say: **no Perron–Frobenius theorem** (positive spectral radius realized as an eigenvalue with a positive eigenvector) exists in this tree; the only "Perron" hit in the whole tree is a keyword tag in that def file's docstring.

**C8 — retracted 2026-12-03 (WAVE `deleg_804034e6` task-2 vs SELF-authored header): "Rothbard's named premise does not close the gap" and "nothing ordinal closes it."** Both were in the header of `Econ/Demand.lean` and both are false as written. Our Giffen agent is excluded by the premise he actually states: at printed p. 131 the purchase is "determined by the position of the sale good and the purchase good on his value scale", yielding "lower maximum buying prices for each successive horse bought" (p. 124). Formalized, a ladder of maximum buying prices gives non-rising demand with **no** monotonicity assumed on the ladder (`ladder_never_rises`), and no ladder represents our agent at all (`this_buyer_has_no_ladder`: the second unit's maximum buying price is forced below 2 and above 3 by two `decide`-checked optimality facts). A reservation ladder is itself an ordinal condition, so "nothing ordinal closes it" was wrong twice over. What survives, and is the honest finding: his premise is **load-bearing** — drop it and the reversal is realizable. Retracted from the file header, not softened.

**C9 — corrected 2026-12-03 (WAVE `deleg_804034e6` task-2): "hidden premise".** I wrote that the one-unit restriction was a hidden premise of a proposition Rothbard derived from the action axiom alone. It is announced, at printed p. 122: "Up to this point we have assumed, for the sake of simplicity and clarity, that each demander, as well as each supplier, was limited to one unit of the good." Nothing is hidden. What he leaves unstated is the *weight* he is putting on it, and his own word for that weight is "reinforce" (p. 124).

**C10 — deleted 2026-12-03 (WAVE `deleg_804034e6` task-1): "strongly inferior in the numeraire".** Inferiority is an income-effect claim and no declaration in `Econ/Demand.lean` examines behaviour across incomes; at price 3 in our own table demand *rises* with income. The file's own limits section already conceded that income and substitution effects are not separable here, so the sentence contradicted its neighbour. "Giffen" is now used in this repository only in the weak sense of an upward-sloping quantity-price pair, and says so.

**C11 — self-correction of a formal claim 2026-12-03 (WAVE `deleg_804034e6` task-1): the two-unit refutation was not proved in our own framework.** `giffenRank` lives on `Fin 3 × Fin 7`, while `Pref.rank` is `ℕ → ℕ → ℕ` and `optimum` quantifies over all of `ℕ × ℕ`. So the file contained **no `Pref` instance and no optimality fact** for its counterexample, and `Fin 3` silently deleted the three-unit bundle, which is affordable at price 2 and income 6 in the file's own model (`affordable 2 6 3 0`). The README sentence "the general claim refuted by an explicit counterexample" was therefore licensed by nothing compiled. Repaired in place: `grank` extends the table to all of `ℕ × ℕ` with **no value changed on the original 21 grid points** (`extends_giffenRank`), and `giffen_optimum_price2`, `giffen_optimum_price3`, `two_unit_law_is_false` prove the two optima over the full budget sets. The older `Fin`-bounded declarations remain, because they are true and their ledger rows say what they check.

**C12 — attribution precision 2026-12-03 (WAVE `deleg_804034e6` task-2): the p. 120 sentence is about market demand, not an individual's.** Its subject is demanders with low maximum buying prices who "begin to drop out" as price rises, under the one-unit restriction; each buyer holds one unit ("five horses will be sold to five buyers", p. 116). `one_unit_law_of_demand` is a per-buyer theorem and is therefore **stronger** than the sentence it was written to test: his market curve is the sum of individual schedules, an operation he prescribes at p. 124 ("they can be added to form a resultant demand curve"). Say "we prove more than he did, from less than he assumed" rather than "we formalized his claim".

**C13 — corrected 2026-12-03 (WAVE `deleg_f51b43f8` task-1 vs SELF-authored header/README §8): "`Shape.lean` formalizes Mises's master-builder mechanism."** It does not. Read above the simile (`ha.txt` 30733–30735): "If this man **overestimates the quantity of the available supply**, he drafts a plan for the execution of which the means at his disposal are not sufficient." Mises's builder fails because the plan's *total exceeds the stock* — a lump error, supply as a stock on hand with no arrival schedule. `Econ/Shape.lean`'s failure mode (`lump_does_not_imply_prefix`, `shape_matters`) is the opposite: the total fits and only the *timing* fails. A prefix/timing violation is our mechanism, invited by the "not overinvestment but inappropriate employment" sentence, not his. `Shape.lean` now carries a "Faithfulness: where this model is NOT Mises's mechanism" section, README §8 is scoped to match, and the `austrian-map` rows for that passage no longer say "proved here" without the caveat. What survives is a plain fact needing no economist: executability against a dated supply is not a function of total outlay.

**C14 — defect fixed 2026-12-03 (SELF, found while compiling Shape after adding a theorem): `Econ/Shape.lean`, `Econ/Pipeline.lean`, and `Econ/Aggregate.lean` shipped every declaration PRIVATE.** All three had `module` + `public import Mathlib` but were missing `public section`, so `#print axioms` reported `_private.Econ.Shape.0.Econ.Shape.shape_matters` — the exact symptom the project notes warn about. The proofs were fine and the verification gate stayed green, because R2/R3 parse the axiom set from the line and R4 only counts declarations, so a whole file of uncitable theorems was invisible to every check. A reference whose theorems no downstream file or paper can name is not a reference. Fix: added `public section` to both files; `Pipeline.lean` additionally needed `@[expose]` on `needA`/`needB` because a bare `rfl` (`nothing_is_due_after_completion : needA 3 = 0`) unfolds them at export. Names now print as `Econ.Shape.*` / `Econ.Pipeline.*`. **Gate implication recorded for later:** the gate should fail any `module` file that has `namespace` but no `public section`; for now this is a manual check.

**C15 — corrected 2026-12-03 (WAVE `deleg_0587b9b9` task-0 vs SELF-authored `Econ/Pipeline.lean` + README §9): "the switch happens exactly at the tight budget" and the theorem name `binding_date_switches_at_the_tight_budget`.** Both over-claimed. The theorem evaluated `dmax` at two budgets (`dmax 10`, `dmax 12`) and asserted nothing about a switch over all `S₀`; and at the showcased budget `S₀ = 10` the two arms of `min (S₀-6) ((S₀-2)/2)` are **equal** (both 4), so there is no unique "binding date" there — the name and the README's "at a tight budget it is next period's" implied a binder that does not uniquely exist at 10. Worse, the reviewer's `general_case.py` showed the crossing point depends on the chosen bill schedule, and `(10,6,2)` is an arithmetic progression — the measure-zero case where "crosses at the tight budget" holds — so the explanation was an artifact of the example, not a Hayekian fact. Fixes: theorem renamed to `dmax_at_two_budgets` (states exactly what it proves: two point values, arms tie at 10); the file header's "correct there and nowhere else" and README's "switch happens exactly at the tight budget" scoped to "on this schedule, at these two budgets"; "smallest pipeline" superlative dropped. Also corrected the header/README fork claim that "requiring the fund nonnegative after completion makes Hayek unambiguously right" — that counterfactual is not formalized here, and the reviewer's off-file check found it is no clean rescue (too strict at the tight budget; zero-sustainable forever). The genuinely load-bearing, schedule-independent fact — that the sustainable maximum `dmax` rises with `S₀` while the one-period statistic is fixed — is what the split verdict really rests on, and is now stated that way rather than as a knife-edge crossing.

**C19 — added 2026-12-03 (`Econ/Processes.lean`, new file; source status: PRIMARY OPENED for the one quotation, ours for everything else).** The quotation this file hangs on is Hayek's three-way split of the investable fund, "*Prices and Production*", "A Reply to a Criticism" §II, printed p. 139: "During every successive period of investment, part of the fund available will be used to start new processes, part to advance processes which are already under way, and part to complete the most advanced processes" (`hayek/pp.txt` lines 4776–4780, opened; the same passage §4d already logs for the fall-off sentence). Nothing else in the file is a source claim. Specifically: **the processes, the dates, the `if`-chain encoding and every numeral are ours.** `Process := ℕ → ℝ` and `aggregate` as a dated pointwise sum are our modelling choice; so are the nine schedules `procA`–`procI`. The two results that connect to the Pipeline examples (`needA_is_three_processes`, `needC_is_three_processes`) are therefore **facts about our own two files**, and are logged as self-citations: the sources are `Econ/Pipeline.lean`'s `needA`/`needC` and this file, both verified by compiling against the built modules rather than by reading. The structural theorem (`aggregate_noninc_of_processes_noninc` and its contrapositive `rising_aggregate_needs_a_ramping_process`) is a statement about finite sums over `ℝ` — true in any ordered additive group, with no economics in the proof — and must not be cited as Hayek's; what is Hayek's is the *observation that a rising total is exactly the case his statistic cannot express*, which is our reading of his "rate at which the need ... decreases" phrase, already flagged as a reading in §4d. The reading of "a new process has started" as "the schedule is larger at date 1 than at date 0" is an **encoding of a temporal notion inside a static schedule**, and is stated in the file header as such: nothing in this file models the act of starting. Corpus 113 → **122**.

**C18 — added 2026-12-03 (from `deleg_0587b9b9` task-1 (b), the reviewer's exact-rational "Ex.3"): the literal only-when is now refuted, not just the identification.** C17 noted the one gap — the file had a counterexample to Hayek's *identification* (the buffer: fall-off above the instantaneous need-decay, yet safe) but none to his literal "only when the fall-off is faster than this rate does the structure fail." Added `instantaneous_reading_misses_a_failure`: a **non-arithmetic** wind-down (bills 10, 6, 3), budget `S₀ = 10`, fall-off `d = 3.9`. The instantaneous reading of "this rate" is `10 − 6 = 4`, and `3.9 ≤ 4`, so Hayek's "at any moment" test sees no fall-off "faster than this rate" — yet the structure fails at date 2 (`10 − 2·3.9 = 2.2 < 3`). This is the false-negative twin of the buffer's false-positive. The lesson is now stated as a pincer: under the instantaneous reading of "this rate" the sentence is wrong in **both** directions (too strict under slack, too lax here); it is correct only under the reading "this rate" = the true maximum (`min (10−6) ((10−3)/2) = 3.5` for this schedule), and that maximum is not a quantity observable "at any moment," which is the exact phrase Hayek's claim turns on. The `10,6,3` schedule was chosen to be an arithmetic progression's opposite (a decelerating wind-down), per task-0 Q6's trichotomy. No source-text change: this is our result about the quantity Hayek named, not a new Hayek quotation. Corpus 112→**113**.

**C17 — corrected 2026-12-03 (WAVE `deleg_0587b9b9`, full Pipeline review, both tasks).** The earlier pass on this review (from its transcript tail) had already renamed `binding_date_switches_at_the_tight_budget`→`dmax_at_two_budgets` and scoped README §9's "switch exactly at the tight budget"/"smallest pipeline". The full text exposed four more. (1) **`dmax` docstring over-claimed**: it stated "the largest constant rate at which the fund can fall" with **no `S₀` guard**, which is false for `S₀ < 10` — there the first bill is uncoverable for every `d`, the feasible set is empty, and `dmax 5 = -1` is a number naming a *nonexistent* maximum. The domain `10 ≤ S₀` is now stated at the definition. (2) **`not_feasible_above_sustainable` carried a dead `hle : 10 ≤ S₀`** (Lean's own linter flagged it unused; the bound holds for all `S₀`) — dropped, theorem strengthened. (3) **The buffer example's docstring charged Hayek a converse he never asserted**: it read "Hayek's test says faster than this rate, so it should interfere. It does not," which attacks the *sufficiency* (faster ⇒ collapse) that the file's own header disclaims and Hayek's "only when" does not state (pp. 4781–4811 run in the necessity/contrapositive direction; no "if faster then abandoned" sentence exists in the whole Appendix — task-1 (a)). Reframed: the buffer refutes Hayek's **identification** — that the max safe fall-off *equals* the instantaneous completion-need decay (`N(0)−N(1)=4`) — which the `dmax` theorems genuinely do refute, since the true maximum is `5`. (4) **The missing general fact is now present**: `covers_iff` (`covers S₀ d ↔ (10 ≤ S₀ ∧ d ≤ dmax S₀)`) and `downward_closed` were "available in ~12 lines" and its absence was a real gap because the half-line characterization is what README §9's narrative rests on; both added (corpus 110→**112**). Also disclosed at the definition: `needA`'s post-completion wildcard reaches no other theorem (setting it nonzero kills only `nothing_is_due_after_completion`), so the apparatus is blind to dates past 2 and the "through date 3" fork is a modelling choice; `needB` never enters `covers`; the numerals `10,6,2` are ours and are deliberately an **arithmetic progression**, which is exactly why the switch-at-tight-budget reading is a knife-edge artifact (task-0 Q6: AP ≈ 5% of decreasing schedules; decelerating ≈32% moves the switch above tight; accelerating ≈63% is wrong *at* tight). What remains genuinely open and unformalized: a **missed failure** that would refute Hayek's literal only-when itself (the reviewer's exact-rational Ex.3: three processes, no buffer, `S₀=10`, `d=3.9 ≤ r=4` yet fails at date 2) — the file has a counterexample to the *identification*, not yet to the *only-when*; that build is the next concrete step.

**C16 — corrected 2026-12-03 (WAVE `deleg_f51b43f8` task-2, the "decisive tell"): `shape_matters`'s docstring inverted Mises's own diagnosis.** It said "the builder who oversizes the groundwork and foundations has spent no more in total than the one who did not." Mises's builder spends **more** in total — "If this man overestimates the quantity of the available supply, he drafts a plan for the execution of which the means at his disposal are not sufficient" (ha.txt 30733–30735); that is the whole content of his error. Attributing "spent no more in total" to him is the exact opposite, and the header bullet compounded it by calling `shape_matters` "the formal content of 'not overinvestment, but inappropriate employment'" — a sentence the file's own new faithfulness section below contradicts. Fixed: docstring and header bullet now state the file's content as a dated/undated feasibility fact explicitly **not** mapped onto Mises's builder. Same pass, from the full review text: `lump_cannot_see_shape` demoted to "the `lumpOK` instance of `total_only_blind`" (it is Leibniz on the definition; its docstring had sold it as "the general negative" and claimed it made `stageOK` "necessary"); `prefix_implies_lump` relabelled a by-construction projection (proof is `h.2`); "two stages is the whole phenomenon" recast as an undisclosed design limit (the `Supply` record has no intermediate-deadline field, so n≥3 misses are inexpressible); and the reviewer's D4 added — Mises's "wrong lines, i.e., malinvestment" (30690–30691) means non-complementarity of goods, a third reading that is neither a too-large total nor a late delivery, which `Shape.lean` models neither. The file's block quote of the simile also truncates the overestimates sentence; it is left as the simile quote but the full sentence is now reproduced in the faithfulness section so the omission is disclosed rather than load-bearing.

**C20 — added 2026-12-03 (`Econ/Calculation.lean`, new file; source status: PRIMARY OPENED by me this session for both quoted passages; supplies and mix numbers OURS).** Re-opened the P/Q passage myself in `~/.hermes/cache/scratch/mises-tmc/ECSC.txt`: the lead-in clause "…leaves the employment of material factors of production out of account" at **line 1368**, the stipulation "2 units of a and 8 hours' labor are used in the production of P, and one unit of a and 9 hours' labor in the production of Q" at **1386–1388**, "In terms of labor P and Q are equivalent, but in value terms P is more valuable than Q. The former is false" at **1388–1391**, "only present in such quantities that it becomes an object of economizing" at **1395–1396**, and the second-defect sentence "The second defect in calculation in terms of labor is the ignoring of the different qualities of labor" at **1398–1399**. All of it lies between the printed page-27 footer (line 1378) and page-28 footer (line 1415), i.e. **printed p. 28** — consistent with the §4d record above, which located the example at 1384–1396; this file is the first to formalize it. Quotes transcribed with straight apostrophes against the scan's typographic ones. **What is ours, not Mises's:** the supply `S₀ = ⟨9 labour, 1 material⟩` (he gives no supplies, only the "object of economizing" clause), the skill-mix instance `⟨0,10⟩`/`⟨10,0⟩` against `S₁ = ⟨5,10⟩`, the `Bundle`/`Mix` fixed-coefficient framing, and the whole fibre-constancy apparatus. **What we refuse to claim:** that P is *more valuable* than Q (no value concept is defined here; only `fits`), and anything about ownership or socialism — the file's header states this, and `docs/austrian-map.md` §4 keeps "calculation fails" apart from "therefore private ownership". **Constraint inherited from §4d and applied before shipping:** §4d's verified finding is that "the labour theory goes wrong when a non-labour factor is the **binding constraint**" is **false as phrased** (in Mises's accounting that stratum's multiplier is pinned at zero — binding and rentless — since `v(P)=v(Q)` is his premise; what his example needs is positive scarcity rent). Accordingly the file contains **no** "only binding constraint" claim: the general condition proved is fibre-constancy (`metric_decides_iff_constant_on_fibres`), the concrete positive case is **absence** of the second factor (`one_factor_world_metric_decides`), and rents are not modelled. The map row for this claim carried the retired slogan and is corrected in the same commit. **Novelty, read not assumed:** `libsurvey/praxeology-lean/Praxeology/EconomicCalculation.lean` (627 lines) was read for overlap — its model is a single scalar `laborHours : Task → ℕ` with mechanism-design results (`solvable_iff_common_decision`, `truthful_equilibrium_of_dominance`, `WorkLedger` conservation lemmas); it has no second scarce factor, no embodied-labour metric, no fibre/impossibility result. Single-scalar labour per task is precisely the model Mises's P/Q defeats, so the ground is unoccupied rather than adjacent. Corpus 122 → **132**.

**C21 — added 2026-12-03 (`Econ/LossImputation.lean`, new file; source status: PRIMARY OPENED by me; every witness is Wieser's own, none invented).** Wieser, *Natural Value* (tr. C. G. Commons, 1893), `~/.hermes/cache/scratch/menger/wieser_nv_ucsb.txt`, Book III ch. iv, printed pp. 83–85 — located by page headers in this OCR (p. 84 at line 5602, p. 86 at 5704, p. 100 at 6355), so the locators below are on printed pages, matching the map row's "p. 85". Opened passages: the example itself **5560–5593** ("Suppose three productive elements… a product whose value amounts to 10 units of value… the return of each of these three groups is raised by 3 units, and the three elements accordingly now produce a return amounting to 9 units of value… The loss, therefore, amounts finally to 4, and this is true indifferently of any of the three goods. 12, then, is the value of the three taken together. But this is impossible, since, when most profitably employed, they can give only a return of 10"); the diagnosis **5596–5600** ("The normal and determining assumption… is not that of its loss, but that of its undisturbed possession"); the two-persons passage **5628–5638** ("the higher valuation would be that of the person who had the least to fall back upon"); the footnote **5662–5666** ("Menger reckons this undivided residue to each separate factor instead of charging it to the entire amount… the surplus equals 1 (10-9). Menger calculates it three times instead of only once; thus calculating two units too many, and showing a value of 12 where there is only a return of 10"); and **5658–5660** ("The deciding element is not that portion of the return which is lost through the loss of a good, but that which is secured by its possession"). Quotes transcribed with straight apostrophes against the scan's typographic ones; OCR breaks words mid-line (e.g. "Monger's"/"Meuger's" appear at 5584 and 5664) and we did not silently repair them in the file's block quote beyond ellipsis marks. **Two corrections to our own inventory.** (1) The map row pencilled in "two-factor counterexample where the two losses sum to 20 against a return of 10" — the text has **three** factors, losses of **4** each, total **12** against 10, and the surplus is 1. We ship Wieser's numbers, not the sketch. (2) The row's "ground confirmed open" novelty note stands, but the naming constraint from §6b is honoured explicitly: this file is not `atlas-lean`'s `ProductExhaustion` (Euler/Wicksteed CRS identity), not their `InputOutput/` Leontief system, not `praxeology-lean`'s `ordinal_backward_value_imputation`; the header says so. **The central caveat, stated in the file header:** these theorems are about the procedure **as Wieser reports Menger's method**; whether Menger's *Principles* actually reckons the residue to each factor is a separate question about a different book and is NOT settled here — which is why no declaration is named after Menger. Wieser's own positive procedure is quoted, not formalized (the passage supplies no algorithm), so nothing here establishes that his account is correct. Numbers 3/10/9/4/12 are his; the general statement drops his uniform 3-per-element stipulation and needs only the total of the outside options. **mathlib name audit addition (pinned v4.36.0, SELF greps):** `Finset.sum_erase` in the form `(∑ x ∈ s.erase a, f x) = ∑ x ∈ s, f x - f a` **does not exist** (ripgrep for `theorem sum_erase` across `.lake/packages/mathlib/Mathlib` returns 0); the available additive form is `sum_erase_add` (`∑ erase + f a = ∑ s`), which our helper proves the subtraction from with `linarith`. Environment trap recorded separately: this mathlib's Finset big-operator domain binder is **`∈`** — `∑ x in s, f x` fails to parse with "unexpected token 'in'". Corpus 132 → **142**.

---

## 4. Kiyotaki–Wright: what the model actually is (from the read copy; formulas OCR-suspect)

**Standing decision 2026-12-03 (Salt): no publisher PDF is available to him.** The
⚠-flagged formulas therefore never enter the corpus as facts. Any later result that
needs one must carry it as a **named hypothesis in the theorem statement**, listed in
`docs/ledger.md` as unverified source content. If a future copy of the paper resolves
one, the hypothesis is discharged in a commit that says so — we do not quietly
upgrade a guess.

Environment (§II): three indivisible commodities; continuum of agents in equal proportions of types 1,2,3; "type i agents derive utility only from the consumption of good i and are able to produce only good i\* ≠ i"; two specializations analyzed separately (Model A: 1\*=2, 2\*=3, 3\*=1; Model B: 1\*=3, 2\*=1, 3\*=2) and "these are not simply relabelings of the same economy". Storage cost ordering ⚠ `c_i3 > c_i2 > c_i1 > 0`; one unit storable at a time; utility `U_i`, production disutility `D_i`, discount `β ∈ (0,1)`; `u_i ≡ U_i − D_i`; Assumption A ⚠ `u_i > (c_ii* − c_ik)/(1−β)`; random pairwise matching, one-for-one swaps, no credit "since a given pair will meet again with probability zero"; `b ≡ β/3`.

Strategy (§II, verbatim): "we restrict attention to strategies for i that depend only on the good j he has in inventory and the good k in the inventory of the agent with whom he is currently matched. Let τᵢ(j,k) = 1 if i wants to trade j for k, and zero otherwise. Then when type i with good j meets type h with good k, they trade if and only if ⚠ τᵢ(j,k)·τ_h(k,j) = 1." Optimality rule as printed: "τᵢ(j,k) = 1 iff V_ik > V_ij". Equilibrium = steady-state Nash (maximization + rational expectations on the inventory distribution). Their own note that this is a finite enumeration: "there are exactly eight ways to choose max(V_12,V_13), max(V_21,V_23), and max(V_31,V_32)". Degenerate no-trade equilibrium is explicitly set aside in a footnote.

Definition that matters for us (§I, verbatim): "When a commodity is accepted in trade not to be consumed or used in production, but to be used to facilitate further trade, it becomes a medium of exchange and is called commodity money." And §III, quoting Wicksell: good 1 "is the unique medium of exchange, or commodity money, in this equilibrium" — type II agents "act as middlemen, transferring good 1 from type III to type I". Also: "This is an example of an object being used as a medium of exchange in spite of the fact that it is dominated in rate of return by another object (see Hicks 1935)."

Theorems (verbatim structure): **Theorem 1 (Model A)** (a) if ⚠ `c_13 − c_12 > 0.5·b·u_1` there is a **unique** equilibrium, all fundamental, good 1 the unique commodity money; (b) if ⚠ `c_13 − c_12 < (√2−1)·b·u_1` there is a **unique** equilibrium in which type I speculates and **both goods 1 and 3** circulate; (c) "these are the only equilibria" — and in the intermediate region **"no pure strategy, steady-state equilibria exist"**, with mixed-strategy existence only asserted "details are available on request". **Theorem 2 (Model B)**: fundamental equilibrium with goods 1 and 2 always exists; a second equilibrium with goods 2 and 3 exists under two further inequalities; "these are the only equilibria"; in a nonempty parameter region the two coexist and which one obtains "depend[s] solely on extrinsic beliefs". **Theorem 3**: a fiat good 0 (⚠ `c_i0 = 0`) circulates as the only general medium under two printed inequalities.

Three things the paper gives us that the naive story does not: non-uniqueness (Model B, belief-driven selection), **non-existence** of pure steady-state equilibria in a gap (Model A), and Pareto-noncomparability of the two Model B equilibria. Any formalization that reproduces all three is describing something real about money rather than restating a fable.

⚠ Two spots to re-check against the publisher PDF: Theorem 2's second inequality (`u_2` in prose vs `u_3` in the theorem statement) and an Appendix derivative (`βu_2/∂π`).

---

## 4b. Austrian primary texts opened by me, with the extractable claim

| Text | Acquisition | Status | What is actually there |
|---|---|---|---|
| Carl Menger, *Principles of Economics* (1871), trans. Dingwall & Hoselitz, Mises Institute 2007 repr., ISBN 978-1-933550-12-1 | `https://cdn.mises.org/Principles%20of%20Economics_3.pdf` (URL-encoded form returns 200, 1,949,733 B; the non-encoded `Principles_Of_Economics_2.pdf` returns **403**; archive.org's `principlesofecon0000meng` djvu text returns **403**) | **PRIMARY OPENED** (own `pdftotext`, 758,794 chars). Cite by **chapter and section**, not page: the printed pagination of this reprint is not the 1871 pagination | Ch. I §3, the four prerequisites of goods-character, quoted verbatim below. Immediately after it Menger adds the loss-of-goods-character paragraph, and then — important for us — the passage on things **treated as goods that are not**, "most cosmetics, all charms, the majority of medicines administered to the sick by peoples of early stages of culture", which is a *false-belief-as-demand* passage |
| Ludwig von Mises, *Human Action* (1949) ch. XX §6 | `archive.org/download/humanaction_201909/Human Action_djvu.txt`, 2,559,825 chars | **PRIMARY OPENED**. Recorded in §1 with the master-builder quote | The master-builder simile, and the sentence that rules out overinvestment as the diagnosis |
| Ludwig von Mises, *The Theory of Money and Credit* | `cdn.mises.org/The%20Theory%20of%20Money%20and%20Credit_2.pdf`, `pdftotext` → 1,140,298 chars | **PRIMARY OPENED, negative result**: 0 occurrences of "brick", 0 of "builder". The bricks analogy standardly attributed to this book is **not in it** | The regression theorem of money's value. Not the bricks story |

Verbatim, Menger *Principles* ch. I §3, from our own extraction:

> If a thing is to become a good, or in other words, if it is to acquire
> goods-character, all four of the following prerequisites must be simultaneously
> present: 1. A human need. 2. Such properties as render the thing capable of being
> brought into a causal connection with the satisfaction of this need. 3. Human
> knowledge of this causal connection. 4. Command of the thing sufficient to direct
> it to the satisfaction of the need.
>
> Only when all four of these prerequisites are present simultaneously can a thing
> become a good. When even one of them is absent, a thing cannot acquire
> goods-character, and a thing already possessing goods-character would lose it at
> once if but one of the four prerequisites ceased to be present.

And Menger's own gloss on what the definition is *not*, footnote 4 to that passage:

> From this it is evident that goods-character is nothing inherent in goods and not a
> property of goods, but merely a relationship between certain things and men, the
> things obviously ceasing to be goods with the disappearance of this relationship.

What is extractable, and how strongly:

* The four-prerequisites statement is a conjunction with an explicit
  necessity-and-sufficiency claim ("all four ... simultaneously"; "when even one of
  them is absent ... cannot"). That is a legitimate formalization target, but as
  *definition plus equivalence* it is a bookkeeping exercise, not a theorem. We say so
  in the ledger so nobody later mistakes the file for a result.
* The same page distinguishes the **four independent ways a thing stops being a good**,
  which is where a real question lives: the four conditions are not independent of each
  other in general (knowledge of a causal connection presupposes the connection), so a
  formalization can ask whether the conjunction is minimal, or whether some conditions
  entail others. A non-degeneracy or independence result here would be a genuine
  sharpening of Menger rather than a transcription of him, and it would be ours.
* Ch. II onward, the value of **higher-order goods** (productive inputs) is imputed from
  the value of their products. That is the imputation problem, and it is the same object
  our bricks file touches: complementary inputs with one joint output, where an input's
  worth is residual. This is the strongest extractable Austrian item we have found, and
  it connects to Wieser's imputation and to the Böhm-Bawerk/Wieser dispute.
* Do **not** formalize Menger's "most cosmetics, all charms" passage as a demand
  failure without noting that whether a thing *is* a good depends on condition 2 being
  true, so the passage is about belief tracking reality, not about subjective value
  being arbitrary.

---

## 4c. Source wave `deleg_c1904fbf` (8 readers, Austrian primaries), and what it killed

Eight readers, each instructed to open a primary and report only what is on the page.
Their full inventories are on this machine, not in this repo, because they quote
copyrighted text at length: `/home/salt/.hermes/cache/scratch/{mises-tmc,hayek,bohm,menger,rothbard,rothmoney,modern,libsurvey}/`.
A reader's summary is a *report*, so anything below that we intend to rely on was
re-grepped here. Phantoms are listed with the grep that killed them, per rule 1.

**Primaries opened by readers** (status = their claim; the ones we rely on are re-checked):
Mises *TMC*; Mises "Economic Calculation in the Socialist Commonwealth" (1920); Mises
*Socialism* (1922, Kahane tr.); *Human Action*; Menger *Principles* (Dingwall & Hoselitz,
plus the 1871 German); Wieser *Natural Value* (two scans cross-checked); Hayek *Individualism and Economic Order* (which carries *Use of Knowledge*, *Economics and Knowledge*, *Meaning of Competition*); Hayek *Prices and Production* (2nd ed. 1935 — so page offsets differ from 1931); Böhm-Bawerk *Capital and Interest* and *Positive Theory of Capital* (William Smart's translation, **not** Miaskovsky — cite accordingly); Rothbard *MES*, *What Has Government Done to Our Money?*, *The Case Against the Fed*, *The Mystery of Banking* (read from a mirror of the Mises 2008 edition); Bank of England Quarterly Review 2014 Q1 (McLeay et al.); Diamond–Dybvig 1983; Radner 1972; Laffont–Maskin 1982; Sargent–Wallace 1981.

**Corrections to citations already circulating in this field, all grep-verified by readers:**

| Claim in circulation | Finding |
|---|---|
| "Without private ownership of the means of production there can be no economic calculation" as *Mises* | That sentence is **Salerno's 1990 editor's postscript** to the 1920 article (p. 63), not Mises. Mises's own: "Where there is no free market, there is no pricing mechanism; without a pricing mechanism, there is no economic calculation" (1920, p. 25) |
| Menger's translator is "Sayrs 1950" | The opened title page says **Dingwall & Hoselitz**. Zero grep hits for "Sayrs". A fourth phantom-in waiting |
| "marginal pairs" as Menger 1871 | Phrase occurs only in **Hayek's introduction** to this edition (p. 8); the analysis belongs to Menger's 1883 investigations, which are not open-access |
| Hayek's "net change" terminology in *Use of Knowledge* | The phrase **does not occur** in the essay or anywhere in *IEO*. His words are "how much more or less difficult to procure they have become compared with other things" |
| *Economics and Knowledge* as Economica **4(14)** | Crossref says **4(13)**, Feb 1937 |
| Radner 1972 in *Journal of Economic Theory* | **Econometrica 40(2):289–303** |
| Böhm-Bawerk's "exploitation" refutation resting on a zero-sum slogan ("what one loses the other gains, summing over all exchanges gives zero") | No such sentence in the opened English **or** German corpus including the 1884 first edition. Its closest loci are *Marx's* sentence quoted by Böhm-Bawerk, and **the translator's** gloss in Smart's preface. Do not put it in his mouth |
| Seven sentences quoted around the Rothbard praxeology literature (incl. "the demand curve can never run up and to the right", "ordinal ordination opens a field", numbered postulates at MES pp. 92–94) | **Zero grep hits** in the opened text. Real loci substituted in the reader's report; the phantoms stay listed there |
| Rothbard, "The Federal Reserve Question" | **Not located.** Do not cite; *The Case Against the Fed* chapters cover the intended content |
| Krugman, "The Uneven Austrians" | **No trace found.** Do not cite |

**Two load-bearing negatives we verified ourselves, on this machine, against code:**
* A repo claiming ~54,000 lines of formalized Austrian economics (`praxeology-lean`,
  AleryBerry, Oct–Nov 2026, self-described as AI-assisted and unrefereed) does carry
  business-cycle modules. We read the theorem statements, not the README. Its
  `abct_grounded_frame_cannot_host_two_borrowers` is a **cardinality fact about its own
  two-agent frame** — `3 ≤ Fintype.card (Fin 2)`, therefore `False` — not a claim about
  credit. Grep over its `Praxeology/BusinessCycle/` for `presentValue | discount |
  threshold` attached to a theorem: nothing. So **no present-value, no interest-rate
  threshold, no completion-infeasibility result is claimed there**, which is the space
  `Econ/Structure.lean` occupies. Verified by us on 2026-12-03; if that repo grows, this
  row must be re-checked before it is quoted.
* The pinned mathlib tree was re-grepped here for the five gaps the reader reported:
  `Topology/FixedPoint/` **ABSENT**; `bellman` 0 files; `leontief` 0 files; `brouwer` 3
  files and `kakutani` 6 and `perron` 6 — all of which are docstring or unrelated-name
  hits (Riesz–Markov–Kakutani, Frobenius endomorphism), not the theorems. So:
  **no Brouwer, no Kakutani, no Perron–Frobenius, no Bellman, no preference/utility
  representation in `v4.36.0`.** Live names the same audit found and we spot-checked:
  `Finset.exists_max_image` (`Data/Finset/Max.lean:386`), `Sion.exists_isSaddlePointOn`
  (`Topology/Sion.lean:16` header / :407), `geom_sum_mul` (`Algebra/Ring/GeomSum.lean`),
  `MeasureTheory.IsProbabilityMeasure` (`MeasureTheory/Measure/Typeclasses/Probability.lean:61`).

---

## 4d. Three more Austrian primaries opened by me, 2026-12-03 (wave `deleg_e7bb823a` task-1 located them; I re-opened each passage myself)

The wave's job was to check whether the sources support mathematical content our map had
listed as "provable". In all three cases the passage is real and in the right place, and in all
three cases **the biconditional we had pencilled in is not in the text**. The quotes below are
mine, taken from the extracts, with the extract's line number and the printed page.

### Hayek, *Prices and Production* (2nd ed. 1935), "A Reply to a Criticism" §II — printed p. 139

`~/.hermes/cache/scratch/hayek/pp.txt` lines 4788–4796 (status: **PRIMARY OPENED**):

> There is, therefore, at any moment, a maximum rate at which the rate of saving may fall off,
> without interfering with the new processes already started. It is only when the decrease in
> saving is faster than this rate, at which the need for capital for the purpose of completing
> processes under way decreases, that the incomplete structure cannot be completed and some of
> the investments made in the earlier stages have to be abandoned.

What the sentence says, read carefully: "only when P that Q" makes P **necessary** for Q. So
Hayek commits to *failure ⟹ the fall-off was faster than this rate*. He does not state the
converse, and he does not state an iff. Our map row said "crisp iff-threshold over a finite
completion schedule" — that was our inflation, not his sentence.

The wave's exact-arithmetic finding (`verify_claim_a_buffer.py`, fractions throughout) is the
interesting part: read "this rate" as the *instantaneous* rate at which the unfinished
structure's own capital need is falling, and the converse fails with a buffer. Savings `S(0)=12`
against a need `K = (10, 6, 2, 0)`; a fall-off of 5 per period is faster than every local decay
rate of `K`, and yet `S(t) ≥ K(t)` at every live date, so nothing is interfered with. It also
notes that `K` need not be falling at all — new starts raise it (`K(0)=10 → K(1)=15`) — so "the
rate at which the need for capital decreases" is a per-instant quantity that can be negative,
which is exactly why the instantaneous reading is the wrong one and why "at any moment" is
doing more work in the sentence than a theorem can carry.

**Status of the arithmetic: WAVE-derived, not yet re-run by me.** The quote is verified; the
counterexample will be re-derived in Lean or in exact Python by me before anything is claimed
about it.

### Böhm-Bawerk, *Positive Theory of Capital* (Smart 1891; Stechert 1930 reprint), Book V ch. v — printed pp. 280–281

`~/.hermes/cache/scratch/bohm/ptc.txt`; the page-280 running head is line 15356, and the
sentences are at 15374–15376 and 15396–15397 (status: **PRIMARY OPENED**):

> But such disproportionate prices for goods of different periods of remoteness could not long
> hold. By a kind of time arbitrage they would very soon be brought into an equal ratio.

and, after the numerical example (agio 5 against next year, 20 against two years, 40 against
three; the speculator chain 1000 → 1050 of 1889 → 1102½ of 1890 against 1200 received, "a
utility of about 100 units"):

> till such time as the agio is brought directly into proportion with the length of the time.

That last clause is the finding worth recording. Read literally it says **agio proportional to
t**, which is simple interest — and simple interest is exactly what his own chained-vs-direct
arbitrage argument rules out. Böhm-Bawerk states the mechanism that forces compounding and, in
the same paragraph, words the answer as the structure the mechanism destroys. Our intended
theorem (`no_chain_arb_iff_exponential`) is ours; the mechanism is his, and the citation should
say "the mechanism is Böhm-Bawerk p. 280; the theorem is ours" and nothing stronger.

### Mises, *Economic Calculation in the Socialist Commonwealth*, printed p. 28

`~/.hermes/cache/scratch/mises-tmc/ECSC.txt` lines 1384–1396, between the page-27 and page-28
footers at 1378 and 1415 (status: **PRIMARY OPENED**):

> 2 units of a and 8 hours' labor are used in the production of P, and one unit of a and 9
> hours' labor in the production of Q. In terms of labor P and Q are equivalent, but in value
> terms P is more valuable than Q. The former is false, and only the latter corresponds to the
> nature and purpose of calculation.

Mises gives an **example**, not a theorem: a scarce non-labour factor plus a factor-mix
difference ⟹ the labour metric misranks. The converse (if only labour binds, the metric ranks
correctly) and any iff are ours.

Two corrections to our own inventory, both found by exact arithmetic (`verify_claim_c.py`,
`verify_claim_c2.py`, `verify_claim_c3.py`; **WAVE-derived, not yet re-run by me**):

1. Our locator "pp. 28–29" over-counts by one in this printing; the example sits on p. 28.
2. The phrasing we had pencilled in — the labour theory goes wrong when a non-labour factor is
   the **binding constraint** — is wrong as stated. In Mises's own accounting, where a unit of
   `a` costs one labour-hour plus a free gift from a scarce stratum, the labour-minimizing
   program pins that stratum's multiplier at **zero**: binding, and rentless, precisely because
   `v(P) = v(Q)` is his premise. What his example needs is **positive scarcity rent**, not
   bindingness. Whether the words "binding constraint" ever appear near this passage is
   unverified; what is verified is that the concept does the work only if it means rent.

Locator note on the earlier rows: our map cited Böhm-Bawerk at "p. 283" for the summary of this
passage. In the printing on this machine the passage is at pp. 280–281. The correction stands in
this ledger rather than silently editing the earlier row.

---

## 5. mathlib name audit (pinned `v4.36.0` snapshot; SELF greps, paths relative to `.lake/packages/mathlib/Mathlib/`)

| Name | Path | Note |
|---|---|---|
| `le_csSup`, `csSup_le` | `Order/ConditionallyCompleteLattice/Basic.lean:101,105` | alive; used heavily in mathlib itself |
| `Set.Finite.bddAbove` | `Data/Set/Finite/Lattice.lean:413` | **section requires `[Preorder α] [IsDirectedOrder α] [Nonempty α]`** |
| `Set.Finite.image` / `Finset.finite_toSet` | `Data/Set/Finite/Basic.lean:575` / `:363` | |
| `Finset.coe_image` | `Data/Finset/Image.lean:330` | `@[simp, norm_cast]` |
| `Set.mem_setOf_eq` | **deprecated alias** (`Data/Set/Operations.lean:76`, `since 2026-07-09`) | **write `Set.mem_ofPred_eq` (`:74`)**; the old name still elaborates but warns |
| `iSup_prod` / `biSup_prod` | `Order/CompleteLattice/Basic.lean:689,697` | the rectangle lemma's likely home |
| `ciSup_prod` | `Order/ConditionallyCompleteLattice/Indexed.lean:154` (bounded-above hypothesis), plus a `Fintype` form at `Data/Fintype/Order.lean:301` | |
| `iSup_pi`, `ciSup_pi`, `biSup_pi` | **absent** (0 occurrences) | do not plan a Pi-indexed supremum split; do it by induction or `Finset.sup` |
| `exists_deriv_eq_zero` | `Analysis/Calculus/LocalExtr/Rolle.lean:61` | `(hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hfI : f a = f b)` |
| `exists_ratio_deriv_eq_ratio_slope` | `Analysis/Calculus/Deriv/MeanValue.lean:134` | hypotheses come from section variables |
| `Finset.card_powerset` | `Data/Finset/Powerset.lean:102` | `card (powerset s) = 2 ^ card s` — the `2^L` in our counting result |
| `Fintype.card_pi` | `Data/Fintype/BigOperators.lean:135` | needs `[DecidableEq ι] [Fintype ι]` |
| `Set.encard_powerset` | absent | |
| `Nat.pow` | Lean core, not mathlib | `#check`/`#print` confirmed on the pinned toolchain; no axioms |
| `IsLocalMax`, `IsLocalMaxOn` | `Topology/Order/LocalExtr.lean:69,57`; `IsLocalMax.deriv_eq_zero` at `Analysis/Calculus/LocalExtr/Basic.lean:251` | `exists_isLocalMax_deriv_eq_zero` does **not** exist |
| `Matrix.IsIrreducible`, `IsPrimitive` | `LinearAlgebra/Matrix/Irreducible/Defs.lean:83,89` | see C7 |
| `spectralRadius` | `Analysis/Normed/Algebra/Spectrum.lean:81` | Banach-algebra setting |

Communication complexity in mathlib, greps run on the pinned tree with counts: `communication` → 2 (both "affine communication lemma" in algebraic geometry, unrelated), `fooling` → 0, `rectangle bound` → 0, `partition bound` → 0, `decision tree|decisionTree` → 0, `protocol complexity|protocolComplexity` → 0, `communication complexity` → 0. `InformationTheory/` covers Kraft/prefix codes/Hamming/KL, no protocol complexity. **This is a clean negative and we may claim it**, scoped to this version.

---

**C22 — added 2026-12-04 (`Econ/MarginalValue.lean`, new file; map rows 68 and 69; source status: PRIMARY OPENED by me this session; every quoted numeral and every quoted phrase checked against the text before shipping).** Carl Menger, *Principles of Economics* (1871), tr. Dingwall & Hoselitz, Mises Institute 2007 reprint, at `~/.hermes/cache/scratch/roth/menger.txt` (11,771 lines). Locators are line numbers in that file **plus** printed pages recovered from running headers, per the §4c rule about reprints: header `The Theory of Value 131` at 4290, `132 Principles of Economics` at 4326, `The Theory of Value 133` at 4358, `The Theory of Value 139` at 4562, `140 Principles of Economics` at 4598. **The law in his words** at 4330–4335 (printed p. 132): "of all the satisfactions secured by means of the whole quantity of a good at the disposal of an economizing individual, only those that have the least importance to him are dependent on the availability of a given portion of the whole quantity. Hence the value to this person of any portion of the whole available quantity of the good is equal to the importance to him of the satisfactions of least importance among those assured by the whole quantity and achieved with an equal portion." **His operational question** at 4317–4319: "which satisfaction would not be attained if the economizing individual did not have the given unit at his disposal—that is, if he were to have command of a total amount smaller by that one unit?" **The greedy allocation rule** at 4292–4299: "they will first satisfy, or provide for, those needs whose satisfaction has the greatest importance to them. If there are any goods remaining, they will direct them to the satisfaction of needs that are next in degree of importance to those already satisfied. Any further remainder will be applied consecutively to the satisfaction of needs that come next in degree of importance." **The rank-label language** at 4274–4275: "ranging from an importance of 10 to an importance of 1 in terms of our earlier designations." **The worked example, all four values, in his words** at 4336–4370 (printed pp. 132–133): "Suppose that an individual needs 10 discrete units (or 10 measures) of a good for the full satisfaction of all his needs for that good, that these needs vary in importance from 10 to 1, but that he has only 7 units"; "this individual will satisfy only those of his needs for the good that range in importance from 10 to 4 with the quantity at his command (7 units)"; "only the least of all the satisfactions assured by the whole available quantity of seven units (i.e., the satisfaction whose importance was designated as **4**) would be lost"; "if only **5** units ... each discrete unit or partial quantity of the good would have an importance to him expressed numerically by the figure **6**. If he had **3** units, each one would have an importance to him expressed numerically by the figure **8**. Finally, if he had but a **single** good, its importance would be equal to **10**." Our `menger_value_table` asserts exactly these four pairs and no others; `unit_value_eq` (value = 11 − quantity, 1 ≤ quantity ≤ 10) is **our** generalization of his rule over his example and is labelled as ours in the file header and in the README. **The free-good passage** at 4606–4621 (printed pp. 139–140): "why a pound of drinking water has no value whatsoever to us under ordinary circumstances"; "Under ordinary circumstances, therefore, no human need would have to remain unsatisfied if men were unable to command some particular quantity of drinking water." **His own scope hedge**, which we disclose rather than smooth over, at 4622–4634: "All this holds only for the ordinary circumstances of life ... In the desert, however, ... the value of a pound of water would consequently be greater, for the individual concerned, than the value of a pound of gold." Our `unit_value_positive_iff` and `unit_value_of_surplus` are stated **without** the "usually" hedge, i.e. inside a fixed need set; the desert case is a change of need set, not a counterexample to the rule as encoded, and the file header says so explicitly. **Divergences from the source that we disclose in the file header:** (i) the formula 11 − Q is ours; (ii) `menger_total_value_rises_as_supply_falls` (comparing the total value of two stocks) is ours — he nowhere compares stocks; (iii) ten needs with importances 10..1 is his stipulation for one example, not a general claim; (iv) `Q = 0` is a degenerate input to a question that presupposes holding the good, and the file states what the construction returns there rather than implying Menger addressed it. **Map-row correction:** rows 68 and 69 both said "PROVABLE, NOT YET DONE"; row 68's warning that "his numbers 10..4 are rank labels, not utilities. Encoding him with a differentiable utility function formalizes Samuelson's integration of marginalism, not Menger" is honored by `greedySet_invariant_under_strictMono` (invariance of greedy selection under any strictly increasing re-labelling), which is the file's reason for existing rather than an appendix. Row 69 cited "Menger pp. 116–118" and noted he "places the equality case inconsistently between two formulations (pp. 109 and 116)"; we did **not** adjudicate that inconsistency — our threshold is a property of our encoding over a fixed finite need set, and the row's disclosure note stands as a live question about his texts, not as something this file settles. **mathlib API facts earned here (pinned v4.36.0):** `StrictMono` is a `def`, so dot-projection of a non-existent field fails with "The environment does not contain `Function.lt_lt`" — the iff is the standalone `StrictMono.lt_iff_lt` (`Order/Monotone/Basic.lean:388`); `Fin` extensionality needs `Fin.ext` / `Fin.ext_iff` in the *forward* direction to turn `a = b` into a `val` equality, and `Fin.val_inj` has the opposite orientation; a `(Fin.mk n h : Fin m).val` inside a goal is **not** matched by `simp only [Fin.val_mk]` (warning: "This simp argument is unused") and `omega` treats it as an opaque atom — use `show` to force the definitional reduction. Corpus 142 → **152**.

## 6. Novelty position as of 2026-12-02 (commits recorded in §1)

* **Nisan–Segal Proposition 1: no formalization found in Lean, Rocq/Coq, or Isabelle.** GitHub code searches for `"Nisan" "Segal" language:Lean`, `"Communication Requirements of Efficient Prices"`, `"efficient prices" language:Lean` returned zero; arXiv API searches returned nothing relevant; mathlib4 has zero hits for `auction`, `mechanism design`, `communication complexity`, `Walrasian`, `competitive equilibrium`.
* **But the neighbourhood is crowded and moving fast.** `atlas-lean` (Meta) has the taxation principle, FWT, and a 630-line second-welfare-theorem file with supporting prices, 0 sorries, pushed the day this was checked; `matheconlib` has Rochet's theorem via cyclic monotonicity and Walrasian existence; Isabelle's AFP has had a formal First Welfare Theorem since 2017. Our claim must be exactly: **the message↔price characterization of a decentralized procedure (Prop 1), and its discrete counting corollary** — not "prices were formalized".
* **Money: "first formalization of Kiyotaki–Wright" is false.** `geometrikz/econlib` has a 0-sorry Lean formalization of the KW-**1993** fiat search equilibrium (verified by reading its header and token-counting for 1989/τ/fundamental/speculative: all zero). What remains unowned is the **1989 emergence-and-selection model**: the eight acceptance profiles, fundamental vs speculative equilibria, the non-existence gap, and belief-driven multiplicity. Phrase it that way or not at all.

---

## 6b. Novelty position update, 2026-12-03 (wave `deleg_e7bb823a` task-1)

Six libraries on disk (`libsurvey/`: `praxeology-lean` 61 files / 54,395 lines,
`rafkom72-praxeology-lean` 1,749, `econlib-gh` 1,316 / 225,925, `EconCSLib` 220 / 62,705,
`matheconlib` 394 / 70,264, plus `atlas-lean` reached through the GitHub API because the clone
is ~3.4 GB), the AFP entry list, GitHub code search, and the arXiv API. Verdicts below are the
wave's, read against theorem statements it quoted from source; the ones marked **(me)** I have
since re-checked in the files myself.

* **Bricks / ABCT threshold: UNCLAIMED.** `praxeology-lean` is the only library with
  business-cycle-shaped content and it has **no interest-rate object over `ℝ` at all** — its
  cycles are `ℕ`/`decide` scenarios **(me: `grep -rlE 'theorem.*[Rr]ate.*ℝ'` over all 61 files
  returns zero)**. Its `abct_grounded_frame_cannot_host_two_borrowers` is a
  `Fintype.card (Fin 2)` cardinality fact; `fiveProject_fiduciary_causal_cycle_master` is one
  enumerated run with `malinvestment_proved` as a field. Nothing states a present-value ranking
  over dated processes with a computed unique crossing. The delta to defend is the
  *parametrised threshold*, not the phenomenon.
* **Law of demand from an ordinal value scale: UNCLAIMED, both halves.** The only public Lean
  object called `LawOfDemand` is `econlib-gh`'s **predicate on an arbitrary excess-demand
  function** (`LawOfDemand z D := ∀ p p′ ∈ D, z p ≠ z p′ → cost (p′ − p) (z p′ − z p) < 0`),
  with aggregation algebra on top and its own audit file showing the library's Marshallian
  demand violates it on positive prices. `rafkom72-praxeology-lean`'s `DMU` is Mises's
  rank-of-ends diminishing marginal utility — **(me: `grep -ciE 'price|demand'` on that
  1,749-line file returns 0; `theorem DMU` is at line 930)**. DMU is upstream of our claim, not
  the claim. The Giffen-shaped ordinal counterexample has no counterpart in any prover library
  checked.
* **Wieser imputation: PARTIALLY CLAIMED, and the labels are taken.** `atlas-lean` owns the
  name "ProductExhaustion" for the **Euler/Wicksteed identity** under constant returns
  (`dotProduct_eq_mul_of_competitive_payments`, differentiable `f`, `HasFDerivAt`), and its
  `InputOutput/` modules own the Leontief quantity system (`isGrossOutput_iff`, Neumann-series
  inverse, monotonicity). `praxeology-lean` owns the name
  `ordinal_backward_value_imputation` for a single-agent ordinal marginal-unit fact. "Wieser"
  and "imputation" searched across all six: the only hits are the programmer Eric Wieser in
  `EconCSLib` headers and `IsImputation` (a cooperative-game payoff vector). **What is still
  open is our object**: the literal 3×3 valuation system, exhaustion *given solvability* as
  algebra on that system rather than analysis of a CRS function, and the
  complementary-inputs overcounting witness. When we write it, the file must name those three
  neighbours and say what it does not restate.
* **Unverified corner: the Rocq side.** `coqecon.org` was unreachable from this host and the
  GitHub org 404s, so CoqEcon is covered only indirectly (GitHub search, arXiv). Treat "no Rocq
  formalization exists" as unestablished rather than as a finding.

