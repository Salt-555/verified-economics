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

## 6. Novelty position as of 2026-12-02 (commits recorded in §1)

* **Nisan–Segal Proposition 1: no formalization found in Lean, Rocq/Coq, or Isabelle.** GitHub code searches for `"Nisan" "Segal" language:Lean`, `"Communication Requirements of Efficient Prices"`, `"efficient prices" language:Lean` returned zero; arXiv API searches returned nothing relevant; mathlib4 has zero hits for `auction`, `mechanism design`, `communication complexity`, `Walrasian`, `competitive equilibrium`.
* **But the neighbourhood is crowded and moving fast.** `atlas-lean` (Meta) has the taxation principle, FWT, and a 630-line second-welfare-theorem file with supporting prices, 0 sorries, pushed the day this was checked; `matheconlib` has Rochet's theorem via cyclic monotonicity and Walrasian existence; Isabelle's AFP has had a formal First Welfare Theorem since 2017. Our claim must be exactly: **the message↔price characterization of a decentralized procedure (Prop 1), and its discrete counting corollary** — not "prices were formalized".
* **Money: "first formalization of Kiyotaki–Wright" is false.** `geometrikz/econlib` has a 0-sorry Lean formalization of the KW-**1993** fiat search equilibrium (verified by reading its header and token-counting for 1989/τ/fundamental/speculative: all zero). What remains unowned is the **1989 emergence-and-selection model**: the eight acceptance profiles, fundamental vs speculative equilibria, the non-existence gap, and belief-driven multiplicity. Phrase it that way or not at all.
