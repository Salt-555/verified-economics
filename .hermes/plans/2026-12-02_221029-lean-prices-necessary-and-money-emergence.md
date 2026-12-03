# Prices Are Necessary, and a Medium Emerges — Lean Verification + Paper Plan

> **For Hermes:** Use subagent-driven-development skill to implement this plan task-by-task.

**Goal:** Produce two machine-checked results and one publishable artifact: (A) that any protocol reaching efficient allocations must carry supporting prices (Nisan–Segal 2006, Proposition 1), and (B) that spot barter is combinatorially unavailable at scale while a non-consumed commodity circulates in equilibrium — with every claim and every citation checked by subagents against primary sources before it enters the paper.

**Architecture:** One Lean 4 + mathlib workspace, corpus in `Econ/`, gated by `scripts/check.sh` (per-file kernel audit plus six planted detector failures). Every cited source gets a row in `docs/citations.md` recording whether we opened the primary text. Paper text is generated from the corpus's declarations and ledger, not from memory.

**Tech Stack:** Lean 4 (`leanprover/lean4:v4.36.0`), mathlib pinned `rev = "v4.36.0"`, `lake`, bash gate script, `gh`/`curl` for repo verification, LaTeX/Markdown for the paper.

Project root: `/home/salt/.local/share/lean-math/mathlib-lab` (git `master`, no remote).

---

## Quality bar

Every row is a command, run from the project root. Final phase re-runs all of them.

| # | Gate | Target | Command |
|---|---|---|---|
| G1 | Corpus builds | exit 0 | `export PATH="$HOME/.elan/bin:$PATH" && lake build` |
| G2 | No `sorry`, no user axioms, all detectors live | `ALL GATES PASS`, exit 0 | `bash scripts/check.sh` |
| G3 | Detectors demonstrably fire | exactly 6 lines `self-test OK: shape #N rejected` + 1 line `counter-control OK` | `bash scripts/check.sh \| grep -cE 'self-test OK\|counter-control OK'` → `7` |
| G4 | Every declaration audited | gate prints no `FAIL R4` | `bash scripts/check.sh \| grep -c 'FAIL R4'` → `0` |
| G5 | Axiom discipline | exactly one unique axiom set | `bash scripts/check.sh >/dev/null; grep 'depends on axioms' /tmp/lean_axiom_audit.txt \| sed -E 's/.*depends on axioms: //' \| sort -u` → `[propext, Classical.choice, Quot.sound]` |
| G6 | Citation ledger complete | zero rows with blank status | `grep -c '^| [^|]*| *$' docs/citations.md` → `0`, and `grep -c 'PRIMARY OPENED' docs/citations.md` reported in the audit |
| G7 | No unqualified headline in the paper | written verdict in the audit report, 5 yes/no answers | see Task 9.3 |
| G8 | No placeholder prose | zero `TODO`/`TBD`/`XXX` in `docs/` and `Econ/` | `grep -rn 'TODO\|TBD\|XXX' docs/ Econ/ \| wc -l` → `0` |

---

## Hard rules (break these and the work is worthless, not merely wrong)

1. **Every Lean command needs `export PATH="$HOME/.elan/bin:$PATH"` first.**
2. `lake env lean` takes **exactly one file**. Never a glob. The gate already loops.
3. **Theorem and lemma names use `[A-Za-z0-9_]` only, declared at column 0 as `theorem` / `lemma` / `public theorem`.** Gate rule R4 counts declarations with that pattern; unicode subscripts, apostrophes, `private`, `noncomputable theorem`, and mutual `theorem {a, b} :` make the count wrong. Definitions may use any name (they are not counted).
4. **One `#print axioms <name>` line for every `theorem`/`lemma` in the file**, or R4 fails the build.
5. **No `sorry` anywhere in `Econ/` or `Verified/`.** A lemma you cannot finish is stated in `drafts/` as a `Prop`-valued `def` target, exactly as `prop1OnlyIf` is in `drafts/PricesNecessary.lean`. Do not park a `sorry` in the corpus "temporarily".
6. **Citation rule: if we have not opened the primary text, the ledger says `NOT OPENED` and the paper does not cite it for content.** Two phantom citations have already been produced in this project (a fabricated Mirrlees title; a claim that EconCSLib contains `Econ/MediumOfExchange.lean`, disproved by fetching their repo tree: 996 files, none matching money/medium/kiyotaki). A citation is a claim about a document; check the document.
7. **Never write a Lean tactic against an unverified mathlib name.** Grep the pinned tree first (Task 1.1 gives the greps) and paste what actually exists into the commit message.
8. Commit after every task. Messages state what the kernel reported, not what was intended.
9. Nothing is pushed, published, or made public without Salt's explicit go-ahead. No remote is configured.

---

## Claim & citation ledger

**LIVE DOCUMENT: `docs/citations.md`** (written 2026-12-02 from the verification wave). Read it before touching any statement or citation; it holds the verbatim statement inventory of our main source, the mathlib name audit with paths and line numbers, the Kiyotaki–Wright model extraction, and the novelty position with commit SHAs. This plan's rows below are status only.

Rows now settled in the ledger, with the correction each required:

| Item | Status after the wave |
|---|---|
| Nisan & Segal 2006 — real title *"The communication requirements of efficient allocations and supporting prices"*, *JET* 129(1):192–224 | PRIMARY OPENED. My earlier title was a phantom (ledger C1) |
| Prop 1 iff, Prop 2 and Cor 1 (bit branch), Prop 5 (dimension branch), Def 1, Def 2 | quoted verbatim with page locators in the ledger §2; formulas marked ⚠ because our text extraction drops math glyphs |
| Kiyotaki & Wright 1989 — **97(4), August**, 927–954, DOI 10.1086/261634 | model read and extracted (ledger §4); my old issue/DOI was wrong and pointed at a different paper (ledger C2) |
| Mount & Reiter 1974 — *"The informational size of message spaces"*, *JET* 8(2):161–192 | PRIMARY (Crossref). **Nisan–Segal's own printed reference [35] mispaginates it as *JET* 28:1–18, duplicating Jordan** (ledger C5). Jordan 1982 *JET* 28(1):1–18 is the correct one of that pair |
| "Maskin in Feiwel (ed.) 1982, 84–102" | **FALSE — RETRACTED (ledger C3).** The string "Maskin" occurs zero times in our 100k-char copy of the source; no catalogue record for the volume; absent from Maskin's own CV. The claim I wanted it for is Jordan's title |
| Hurwicz 1972 Bell Journal; Reiter "economic rationing problem" | NOT FOUND in any primary record (ledger C4). Not cited |
| EconCSLib | 848 blobs / 220 `.lean` at `7cf3a05`, **no `Econ/` directory at all**; my "996 files" was a counting error (ledger C6). No money, no Nisan–Segal |
| `geometrikz/econlib` `EconLean/Macro/MoneySearch/KiyotakiWright.lean` | read by me: formalizes **KW 1993** fiat search (0 sorries), not the 1989 emergence model. Bounds our money novelty claim |
| `facebookresearch/atlas-lean` | nearest competitor: taxation principle, FWT, 630-line second-welfare-with-supporting-prices, 0 sorries. Read their proofs before writing related work |
| mathlib gap claims | communication complexity: clean zero (may claim). Perron–Frobenius: **must be phrased as "no PF theorem"**, because `Matrix.IsIrreducible` and `spectralRadius` do exist (ledger C7) |
| Mas-Colell 1980, Parkes [37], Walker [48], Menger, Radford, Graeber, Mises, Hayek | NOT OPENED. May frame, may not carry a claim |

---

## Phase 0 — facts before code

*Nothing is formalized until the statements being formalized have been read.*

**Status 2026-12-02 late: Tasks 0.1, 0.2 and 0.3 are DONE** — `docs/citations.md` exists and contains the ledger, the verbatim statement inventory with page locators, and the Kiyotaki–Wright extraction. The wave that produced them also produced ledger corrections C1–C7; read those before using any statement below. **Task 1.1 is DONE** — the name audit is in `docs/citations.md` §5, including the two traps it found (`Set.mem_setOf_eq` is a deprecated alias for `Set.mem_ofPred_eq` in this snapshot; `iSup_pi`/`ciSup_pi` do **not** exist, so no Pi-indexed supremum split).

### Task 0.1: Create the citation ledger — DONE

**Files:** Create `docs/citations.md` with the header row and every row above, status as listed.

Run: `head -6 docs/citations.md`
Expected: the `source | what we use it for | status | locator | verified by` header and rows beginning with the Nisan–Segal row.

Commit: `docs: citation ledger seeded with every source this program touches, statuses honest`

### Task 0.2: Statement inventory of Nisan–Segal

**Why:** the plan may only formalize statements whose exact hypotheses we have read. The cached full text is `~/.hermes/cache/web/web.stanford.edu-78fb8d580c.md` (100,399 chars; the extraction window omitted §4–§8, which is where the counting results live).

Dispatch a read-only subagent with this brief, verbatim: *"Read `/home/salt/.hermes/cache/web/web.stanford.edu-78fb8d580c.md` end to end. For each of Definition 1, Definition 2, Proposition 1, Proposition 2, Lemma 1, Corollary 1, Corollary 2, Corollary 3, Proposition 5, Proposition 10–14: quote the statement verbatim, give the page number as printed in the PDF, and list every hypothesis. Then answer three questions: (a) which result contains the claim that a price must be revealed for each of the 2^L − 1 bundles, exactly as stated; (b) is that statement about cardinality of the message space, its dimension, or bit count; (c) what is the exact 'all monotone prices must be used' statement and where is it. Write no files; return the report."*

Paste the answer into `docs/citations.md` under a `## Nisan–Segal statement inventory` heading.

Commit: `docs: exact statement inventory of Nisan–Segal, quoted with page numbers`

### Task 0.3: Kiyotaki–Wright acquisition gate

Find a legitimately accessible copy of *On Money as a Medium of Exchange* (JPE 97(5), 1989, 927–954) — the JPE archive, a university mirror, or an author working paper. Extract: the three-good/three-type environment, the acceptance-strategy definition, the payoff (value-function) equations, and the list of equilibria with their conditions.

**If not obtainable:** Phase 3 is reduced to the barter-combinatorics row only, and the K–W row is deleted from the plan. We do not formalize a model described to us second-hand, and we do not cite equations we did not read.

Commit: `docs: Kiyotaki–Wright primary text status recorded (<opened | gate failed, Phase 3 reduced>)`

---

## Phase 1 — `Econ/Prices.lean`: messages are prices

*One sentence of why: this is the theorem "any protocol that gets allocation right is secretly a price system", and its proof is eight lines of revealed-preference construction plus one rectangle argument, so the risk is bookkeeping, not mathematics.*

### Task 1.1: Confirm the mathlib names before using them

Run:
```bash
cd .lake/packages/mathlib/Mathlib
grep -rn "theorem le_csSup\b\|theorem csSup_le\b\|theorem Set.Finite.bddAbove\|lemma Set.Finite.bddAbove" Analysis/ MeasureTheory/ 2>/dev/null | head
grep -rn "exists_deriv_eq_zero" Analysis/Calculus/LocalExtr/Rolle.lean | head -3
grep -rn "theorem sum_sub_distrib" Algebra/BigOperators/ | head -3
grep -rniE "communication.?complexity|foolingSet|decisionTree" . | head -3
```
Expected: the first three greps return real declarations with paths; the fourth returns nothing (that absence is our novelty claim and must be re-verified in the version of mathlib we ship against, and recorded in the commit message).

Paste outputs into the commit message. Commit: `chore: pin the mathlib names Phase 1 will rely on; re-confirm communication-complexity absence`

### Task 1.2: Move the spike into the corpus — DONE 2026-12-02 (`Prices.firstWelfare_of_priceEquilibrium`)

**Two things the kernel taught us doing it, both now rules:** a `module` file
without `public section` makes **every declaration private**, and `#print axioms`
then reports `_private.Econ.Prices.0.Prices.firstWelfare_of_priceEquilibrium` — mathlib's
`linter.privateModule` says so in the build log, and a private name is uncitable in a
paper. And a docstring cannot sit directly before `namespace` ("unexpected token
'namespace'; expected 'lemma'"), because a docstring must attach to a declaration.
Header order that works, copied from `Econ/Ricardo.lean`: copyright, `module`,
`public import Mathlib`, module docstring, `public section`, `open`, `namespace`.

**Files:** Create `Econ/Prices.lean`; Modify `Econ.lean`.

Copy the first 11 lines of `Econ/Ricardo.lean` verbatim as the header block of the new file (license header, `module`, `public import Mathlib`, `public section`), then write the module docstring explaining the paper we are formalizing and the **finite-type decision** (agents' admissible valuations form a finite type `V`; the First Welfare Theorem direction needs no finiteness).

Copy, from `drafts/PricesNecessary.lean` (compiles today, exit 0, axioms `[propext, Classical.choice, Quot.sound]`): `Efficient`, `PriceEquilibrium`, `firstWelfare_of_priceEquilibrium`, `Protocol`, `accepted`, `hasExistence`, `realizesEfficient`, `messagePrices`. Rename nothing.

Add to `Econ.lean`:
```
import Econ.Prices
```
(keep it a plain import list, as the file is now).

Run: `bash scripts/check.sh`
Expected: `FAIL R4 (Econ/Prices.lean): 1 declarations but 0 '#print axioms' lines` is impossible here because the spike already carries the audit line for `firstWelfare_of_priceEquilibrium`; expect `ALL GATES PASS`.

Commit: `Econ/Prices.lean: Nisan–Segal Def 1, Def 2 and the First Welfare Theorem direction, in the gated corpus`

### Task 1.3: Two-agent specialization

Restrict the headline development to two agents, because the paper's `2^L − 1` result is a two-agent result and the general case is a later row.

Add `variable {N : Type} [Fintype N]` plus a `noncomputable section`, and one sanity declaration:

```lean
/-- Two agents, as used by the `2^L − 1` price-counting result. -/
theorem two_agents_card : Fintype.card (Fin 2) = 2 := by decide
#print axioms two_agents_card
```

Run: `lake env lean Econ/Prices.lean`, Expected: exit 0, two axiom lines, both `[propext, Classical.choice, Quot.sound]`.

Commit: `Econ/Prices: two-agent specialization scaffold`

### Task 1.4: Obligation (1) of Proposition 1

**Objective:** the announced allocation maximizes each agent's value net of the prices his own message carries — their `pᵢk = sup` construction makes this hold "by construction".

State and prove, for the finite admissible class: for every agent `i`, every `k'`,
`valuation v k' - messagePrices P valuation m k' ≤ valuation v k - messagePrices P valuation m k`
whenever `m ∈ P.accept i (valuation v)`.

Tools to reach for, in this order, grepping before use (rule 7): `le_csSup`, `Set.Finite.bddAbove`, rewriting the set comprehension in `messagePrices` as `(Finset.univ : Finset V).image (·)` via `Set.ext` / `Set.mem_setOf_eq` / `Finset.coe_image`, then `Finset.finite_toSet`.

Run: `lake env lean Econ/Prices.lean` — Expected: exit 0, one more axiom line.

Commit: `Econ/Prices: price-equilibrium condition (1) for the message-carried prices`

### Task 1.5: The rectangle lemma

**Objective:** `Σᵢ sup over the i-fibre of fᵢ = sup over the product of fibres of Σᵢ fᵢ`. This is exactly where they invoke privacy preservation, and it is the only real lemma in Proposition 1.

Formalize it for two agents first, as a standalone lemma over `Fin 2`, over `sSup` of set images. Grep candidates first: `grep -rn "csSup\|iSup_prod\|Prod" .lake/packages/mathlib/Mathlib/Analysis/Convex/Extreme.lean | head` and `grep -rn "theorem csSup_prod\|iSup_prod\|biSup_prod" .lake/packages/mathlib/Mathlib | head`. If no product lemma exists, prove it directly for two agents with `le_antisymm`, `csSup_le`, `le_csSup`, `Exists` elimination on the two fibres, and `Set.Finite.bddAbove`.

Run: `lake env lean Econ/Prices.lean` — Expected: exit 0.

Commit: `Econ/Prices: rectangle lemma — privacy preservation is what makes sum of suprema a supremum`

### Task 1.6: Obligation (2), and Proposition 1 assembled

With Task 1.5 and `Efficient` at every state in the fibre, prove condition (2) of `PriceEquilibrium`, then package the two-agent equivalence:

```lean
/-- Proposition 1, two-agent case, "only if" direction: a protocol that realizes
efficiency has prices assignable to its messages making it a price-equilibrium
protocol. -/
theorem prop1_onlyIf (P : Protocol (Fin 2) K M) (valuation : V → K → ℝ) ...
```
Fill the hypotheses from the inventory in `docs/citations.md` (Task 0.2), not from memory. Convert `prop1OnlyIf` in `drafts/PricesNecessary.lean` into this theorem, then delete the `def`-shaped target.

**The "if" direction already exists** (`firstWelfare_of_priceEquilibrium`); the equivalence is stated as one `theorem prop1` bundling both, with `Iff.intro`.

Run: `bash scripts/check.sh` — Expected: `ALL GATES PASS`, and the new theorem's axiom line present.

Commit: `Econ/Prices: Proposition 1 — a protocol realizes efficiency iff its messages carry supporting prices`

### Task 1.7: Scope note, written into the file header

Add to the module docstring, in these words or sharper ones: what is assumed (a known feasible set `K`, common knowledge of the admissible class, a numéraire with free transfers, agents obeying the protocol), and what the theorem therefore does **not** say (not a claim about markets outperforming planning, not the Mises calculation claim, not any statement about money).

Run: `bash scripts/check.sh` → `ALL GATES PASS`. Commit: `Econ/Prices: scope note — the presuppositions the theorem inherits from the model`

---

## Later phases (one row each; expand only when it becomes current)

| Phase | Deliverable | Completion gate | Kill rule |
|---|---|---|---|
| 2 | `Econ/PricesCount.lean` — **re-scoped by the wave: the bit branch, not the dimension branch.** Formalize Proposition 2 and Corollary 1 for a *finite* type space (efficient protocol ⟹ ≥ log\|U\*\| bits), then instantiate on the discretized combinatorial domain (valuations with values in {0,1}, monotone) using their dual `ṽ(S) = v(L) − v(L∖S)` to fire Corollary 1 at N = 2. Deliverable: a lower bound of `log (Fintype.card V)` bits proved over `Finset`/`Nat` counting, with `Finset.card_powerset` giving the `2^L` | Statements as quoted in `docs/citations.md` §2; G1–G5 green; the file's docstring names which measure we proved (bits) and which we cite (dimension) | **Do not attempt Prop 5 as stated**: it is a *dimension* lower bound (`dim V_gen = 2^L − 1`) under a Hausdorff/box-counting metric on message spaces — metric-dimension machinery we do not have and should not build. Cite it. Equally: "all monotone prices must be used" is abstract/intro/conclusion prose, **not a numbered theorem**; dressing it up as one is the kind of over-claim that kills a paper |
| 3a | `Econ/Barter.lean` — barter's combinatorial failure: on a wants-graph over `n` goods, spot trade succeeds iff a double coincidence (directed edge) exists; adding one universally accepted good cuts the required path length | G1–G5 green; at least one explicit small-`n` instance computed exactly | If the probability form needs measure theory, state it as exact counting over `Finset.univ` (finite model), never as a limit |
| 3b | `Econ/Medium.lean` — **gate PASSED 2026-12-02: Kiyotaki–Wright (1989) model read and extracted, `docs/citations.md` §4.** Enumerate the eight acceptance profiles from `τᵢ(j,k) ∈ {0,1}` with the trade rule `τᵢ(j,k)·τ_h(k,j) = 1` and the optimality rule `τᵢ(j,k) = 1 ↔ Vᵢₖ > Vᵢⱼ`; solve the linear systems for the inventory distributions over exact rationals; reproduce **all three** structural facts the paper proves: Model A uniqueness of the fundamental equilibrium with good 1 as the unique medium, the **gap in which no pure steady-state equilibrium exists**, and Model B's two coexisting equilibria that are Pareto-noncomparable | G1–G5 green; non-uniqueness and non-existence proved, not asserted; every formula re-checked against the publisher PDF (two OCR-suspect spots listed in the ledger) | If a formula cannot be confirmed against the publisher PDF, the theorem is stated with that inequality as an explicit hypothesis and the docstring says why. **Novelty wording is fixed by the ledger: "first formalization of the 1989 emergence-and-selection model", never "first formalization of Kiyotaki–Wright"** — `geometrikz/econlib` already holds the 1993 model with zero sorries |
| 4 | Novelty re-check immediately before writing (a first pass ran 2026-12-02, recorded in `docs/citations.md` §6 with commit SHAs: nothing formalizes Prop 1 in any prover; `atlas-lean` is the nearest neighbour and was pushed the same week) | Written report appended to `docs/citations.md` §6, with the fetched commit SHA and date | If someone has formalized Prop 1, our contribution becomes the discrete counting branch plus the money half plus the scope analysis — say so in the abstract, do not reshape the theorem to look novel |
| 5 | Verification wave on the corpus (below) | Every finding either fixed or logged as accepted with reason | No gate. This phase never ends "clean" without findings reported |
| 6 | Paper A text built from the ledger and the declarations, with the theorem statements rendered as they appear in Lean | G1–G8 | If G6/G7 fail, do not submit |
| 7 | Publication ladder: public repo (Apache-2.0, pinned toolchain), Zenodo DOI via release, arXiv (`cs.MH`/`math.LO`), then Journal of Formalized Reasoning or the ITP/CPP reasoning-in-practice track | Submission receipt | **Blocked until Salt authorizes making the repo public.** Human author is Salt; agent assistance disclosed |

---

## Verification wave (dispatch as read-only subagents; results do not become facts until checked)

Give every reviewer: the corpus path, the rule "assume the claim is wrong until the artifact proves it right", the requirement to label **FACT** (you opened the thing) vs **INFERENCE**, an absolute path plus line range for every code claim, permission to write no files, and a verdict first.

1. **Fact-checker, citations.** Every row of `docs/citations.md` whose status is not `PRIMARY OPENED` is either opened or demoted to "not cited". Independently resolve the Mount & Reiter / Jordan volume conflict from the journals.
2. **Adversarial economist.** Read `Econ/Prices.lean` and the draft abstract. Ask: does the theorem proved support the sentence in the abstract? Where is the scope note too weak? What would a hostile referee at *JET* or at an ITP programme say in the first paragraph?
3. **Lean-domain reviewer.** Read the corpus and `scripts/check.sh`. Check that every non-trivial tactic uses a name that exists in the pinned tree, that no theorem dodges audit (rule 3, rule 4), and that no `Prop`-valued `def` in `Econ/` is quietly standing in for an unproven theorem.
4. **Novelty reviewer.** Re-fetch the EconCSLib tree, search arXiv and GitHub for formalized Nisan–Segal / price-revelation / medium-of-exchange results, and report with commit SHAs and links.
5. **Money-thread reviewer (Phase 3 only).** Check the historical framing against the primary texts, and check that no sentence in the paper claims emergence in "every society".

Verify blocking findings yourself at the prompt before rewriting anything; when two reviewers disagree, settle it by opening the thing.

---

## Files

- Create: `docs/citations.md`, `Econ/Prices.lean`, `Econ/PricesCount.lean`, `Econ/Barter.lean`, `Econ/Medium.lean`, `docs/scope-notes.md`, paper source under `paper/`
- Modify: `Econ.lean` (import each new corpus module), `docs/ledger.md` (a row per new declaration), this plan's Progress tracker
- Reference, unchanged: `drafts/PricesNecessary.lean` (source of the Phase 1 code), `scripts/check.sh`, `~/.hermes/cache/web/web.stanford.edu-78fb8d580c.md`

## Validation

`bash scripts/check.sh` is the whole corpus gate; G3 (six planted failures + one counter-control) is what makes "ALL GATES PASS" mean something. `docs/ledger.md` gains one row per new public declaration, with the axiom set copied from tool output. No claim enters the paper that is not either a declaration in the corpus or a ledger row marked `PRIMARY OPENED`.

## Risks, tradeoffs, open questions

- **RESOLVED 2026-12-02:** the `2^L − 1` result *is* a dimension statement (Prop 5, message-space dimension under a Hausdorff/box-counting metric), so we do not prove it. We prove the discrete branch — Prop 2 / Cor 1 giving `log |U*|` bits on a finite type space, instantiated on the {0,1}-valuation class — and the paper states which measure it formalizes and cites theirs for the continuous one. The failure mode we are avoiding is a weakened theorem wearing the strong headline.
- **The neighbourhood is not empty and it is well funded.** `atlas-lean` (Meta) holds a proved First Welfare Theorem, the taxation principle, and a 630-line supporting-price file, all 0-sorry, pushed the week we started; `matheconlib` holds Rochet's theorem and Walrasian existence. Our differentiator is single and specific: **Proposition 1's characterization of a decentralized procedure's messages as prices, plus its discrete counting corollary.** Before writing related work we must read their statements, not just their file lists, and say precisely what differs. If a reviewer can say "this is the taxation principle with extra steps", the paper dies — the taxation principle is about *payments implementing truthful mechanisms*; Prop 1 is about *what any verification protocol must carry*, which is why it survives with no incentive assumption at all. Say that in the introduction, not in the rebuttal.
- **The numéraire problem is ours too.** Phase 3b is an attempt to *not* inherit the assumption. If it fails, Paper A's scope note must say plainly that money is assumed, and the money-emergence claim must not appear in the abstract.
- **Proposition 1 might read to a referee as a tautology** ("of course the price is the sup of the fibre"). Defence: the equivalence is not the surprise, the *absence of restriction on the language* is, and Parkes proved the same thing only for outcome-independent languages. That citation must be opened before we write that sentence.
- **A hypothesis our statement needs and their prose does not have.** `prop1OnlyIf` as transcribed says: for every state `u` and message `m`, if every agent accepts `m` at `u`, then `messagePrices` supports `h(m)` at `u`. But `messagePrices` takes its supremum over the admissible class `V`, while obligation (1) must hold for `u i`, which need not be in the image of `valuation`. So either states are required to factor through `valuation` (add `(i, v)` with `u i = valuation v`, which is exactly their `u ∈ Λ⁻¹(m)` reading), or the construction must range over all of `N → K → ℝ` (then `sSup` needs boundedness they never assume). This is a reading question about their model, not a Lean annoyance: the finite-class version is the one their §5 discretization and the counting corollary actually use, so we take that branch and say so in the scope note.
- **Novelty decay.** `atlas-lean` was pushed the day we ran the novelty check, and EconCSLib merges weekly. Phase 4 re-runs immediately before writing, not now.
- **Two-authorship of ideas.** The framing in this plan (Proposition 1 as the discrete Hurwicz thermometer; the compression-ratio reading) is our presentation, not a result. Say so in the related-work section rather than letting it read as a priority claim over economists.
- **Open:** does the Mises regression argument have a formalizable content (an expectations recursion with no terminal condition having no fundamentals-determined solution)? Two-day probe, not in any phase until a probe report exists.

## Corrections

*(reserved for findings of the verification wave that change a task body; dated, newest first. Task bodies stay a runbook.)*

---

## Progress tracker

| Phase / task | Status |
|---|---|
| 0.1 citation ledger | ☑ 2026-12-02 — `docs/citations.md` |
| 0.2 Nisan–Segal statement inventory | ☑ 2026-12-02 — ledger §2, with ⚠ formula-reconstruction caveats |
| 0.3 Kiyotaki–Wright acquisition gate | ☑ PASSED — ledger §4; read from a third-party copy of the JSTOR pages, so re-check formulas against the publisher PDF before transcription |
| 1.1 pin mathlib names / re-confirm absence | ☑ 2026-12-02 — ledger §5; two traps found (`mem_setOf_eq` deprecated, `iSup_pi` absent) |
| 1.2 move spike into `Econ/Prices.lean` | ☑ 2026-12-02 — `Prices.firstWelfare_of_priceEquilibrium` clean, `lake build` green, ledger section added |
| 1.3 two-agent scaffold | ☒ superseded 2026-12-03 — `prop1` is proved for an arbitrary `[Fintype N]`, so no two-agent restriction was needed; the two-agent case is an instance, not a scaffold |
| 1.4 obligation (1) | ☑ 2026-12-03 — `Prices.messagePrices_individual_optimal`, no efficiency hypothesis, no economics |
| 1.5 rectangle lemma | ☑ in the finite case, by a different route — `messagePrices_attained` + assembling the per-agent maximizers into one profile (`sum_messagePrices_le_zero`). The general identity `Σᵢ sSup = sSup Σᵢ` was never needed and is **not** proved; do not claim it |
| 1.6 obligation (2) + Proposition 1 | ☑ 2026-12-03 — `Prices.prop1` (iff, both directions), 9 declarations clean; commit `18da7f6` |
| 1.7 scope note | ☑ 2026-12-03 — "Scope actually encoded" section in the file header: Existence is a hypothesis not a field, PP is definitional here, dead-message prices are `0` by the `sSup ∅` convention, and the pre-existing "What this file does not claim" section stands |
| ★ review wave #2 (`deleg_159aeaec`) | ☑ 2026-12-03 — math verdict SOUND (no vacuity/circularity/sorry); four claim-hygiene defects fixed in `090f2e4`; direct-revelation non-vacuity witness added; one gate-detector bug found and fixed (DECL_RE blind to `[Cls]` binders) |
| 2.0 per-agent type spaces (`V : N → Type`) | ☐ ← **prerequisite for Phase 2**. Their `U = U₁ × ⋯ × U_N` allows distinct `Uᵢ`; Corollary 1 ("for each `u₁ ∈ U₁` a dual `u₂ ∈ U₂`") cannot be stated in the current `Protocol`. Refactor first, re-run the gate, then count bits |
| 2 prices-counting result (discrete branch) | ☐ |
| 3a barter combinatorics | ☐ |
| 3b medium-of-exchange enumeration (KW 1989) | ◐ **part 1 landed 2026-12-03**: `Econ/Medium.lean` — environment, `τ`, trade rule + its symmetry, `isMedium` from their §I definition, `eight_ways` (their enumeration computed), barter-has-no-medium, Model A pattern has a medium. 6 declarations, 2 of them axiom-free. Next: the value functions `Vᵢ(j)`, the inventory distribution and the steady-state Nash definition, then the eight-case check — and the ⚠-flagged inequalities enter only as named hypotheses until the publisher PDF is checked |
| 4 novelty re-check | ☐ first pass done 2026-12-02 (ledger §6); re-run immediately before writing |
| 5 verification wave | ☐ wave #1 complete (statement inventory, bibliographic resolution, mathlib audit, K–W acquisition, novelty) — findings folded into the ledger and this plan; corpus wave still pending |
| 6 paper text | ☐ |
| 7 publication ladder | ☐ blocked on Salt |

**Last updated:** 2026-12-03 — **Proposition 1 is proved and committed** (`18da7f6`): `Prices.prop1`, both directions, finite type spaces, nine declarations all on `[propext, Classical.choice, Quot.sound]`, gate ALL GATES PASS with the self-test rejecting planted shapes #1–#6 and the counter-control accepted. Corpus: `Econ/Ricardo.lean` + `Econ/Reswitching.lean` (25 declarations) + `Econ/Prices.lean` (9 + defs). The two hypotheses we add over their prose (`Fintype N`, `Fintype V` via a type space `V` with `valuation : V → K → ℝ`) are named in the file and in `docs/ledger.md`, together with two corrections of my own earlier claims. Adversarial review wave #2 (`deleg_159aeaec`: faithfulness-vs-source, and vacuity/triviality/circularity incl. a direct-revelation non-vacuity example) is in flight — fold its findings in before writing any paper text. Next actions: **1.7 scope note**, then **Phase 2** (the bit-counting branch: Prop 2 / Cor 1, `log |U*|` bits, `{0,1}`-valuations, dual `ṽ(S) = v(L) − v(L∖S)`), and **3b** (Kiyotaki–Wright 1989) remains independent and unblocked.

**Session resume pointer:** read `docs/citations.md` first (ledger, statements, K–W model, mathlib audit, novelty), then this tracker, then run `bash scripts/check.sh`. Project root `~/.local/share/lean-math/mathlib-lab`; every command needs `export PATH="$HOME/.elan/bin:$PATH"`. Phase 1 code source: `drafts/PricesNecessary.lean`. Main source full text: `~/.hermes/cache/web/web.stanford.edu-78fb8d580c.md` (lossy on math glyphs — quotes of prose are safe, formulas are marked ⚠). Wave #1 raw reports: `~/.hermes/cache/delegation/subagent-summary-0-20261202_223858_789098.txt` (statement inventory) and the live transcripts `~/.hermes/cache/delegation/live/deleg_f3d568d6/task-{0..4}.log`. Related program of record: `.hermes/plans/2026-12-02_162042-lean-ricardo-then-reswitching.md` (capital-reversing / Wicksell file lives there; not dropped).
