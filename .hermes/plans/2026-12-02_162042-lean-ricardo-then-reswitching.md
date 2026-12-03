# Ricardo, then Reswitching — Lean 4 Formalization Plan

> **For Hermes:** Use the `subagent-driven-development` skill to implement tasks one at a time, and `lean-math-lab` for every toolchain command.

**Goal:** Produce machine-checked proofs of (Phase A) Ricardo's comparative-advantage mechanism instantiated on his literal 1817 table, and (Phase B) a resolved statement about reswitching of techniques, with every axiom dependency published.

**Architecture:** One existing Lake project (`~/.local/share/lean-math/mathlib-lab`, mathlib v4.36.0 already built, 7.3G) holds a new `Econ` lean library. General theorems are stated over an explicit-parameter `structure`, never over `variables` (see Rules). Phase B is preceded by a numeric precheck in Python so no Lean effort is spent on an example that doesn't actually reswitch.

**Tech Stack:** Lean 4.36.0, mathlib v4.36.0, `lake`, tactics `field_simp ring nlinarith linarith norm_num positivity`, `#print axioms`, git (local repo, no remote).

---

## Quality bar (every row is a command, run again in the final audit)

| Gate | Target | Command (from project root) |
|---|---|---|
| Build | exit 0, `Build completed successfully` | `lake build` |
| No fake proofs | 0 hits | `grep -rn "sorry\|admit\|axiom " Econ/` |
| Axiom ledger clean | no `sorryAx` in any output | `lake env lean Econ/Ricardo.lean 2>&1 \| grep "depends on axioms"` |
| Ledger written | one row per public declaration | `docs/ledger.md` |
| Source traceability | every 1817 number carries its quoted sentence in the docstring | `grep -c "ch. VII" Econ/Ricardo.lean` ≥ 3 |
| Dead drafts out of build | 0 built | `lake build 2>&1 \| grep -c drafts` == 0 |
| Disk | project total < 9G | `du -sh .lake` |

Design rules that need a written verdict, answered in the audit: (1) no theorem's hypothesis is missing from `docs/ledger.md`; (2) no declaration exists to support a claim Salt did not ask for; (3) the formalization states Ricardo's production-side result and does not claim the modern textbook version.

---

## Assumptions (checked, not guessed)

- Toolchain pin `leanprover/lean4:v4.36.0` matches mathlib `rev = "v4.36.0"` in `lakefile.toml`. Both must stay pinned; a mismatch costs a multi-hour mathlib recompile.
- The project directory is already a git repo with toplevel `/home/salt/.local/share/lean-math/mathlib-lab`, zero commits, `.gitignore` already excludes `/.lake`. Commits stay local; no remote, no push.
- `git` present, `python3` 3.14.9 present for the Phase B precheck.
- Verified present in our mathlib copy: `Analysis/LocallyConvex/Separation.lean` (`geometric_hahn_banach_open_point` and kin), cone `hyperplane_separation`, `Topology/Sion.lean`, `Order/SaddlePoint.lean`, `Order/FixedPoints.lean` (Knaster–Tarski), `Algebra/Polynomial/RuleOfSigns.lean` + `Data/List/SignVariations.lean` (Descartes), `Algebra/Polynomial/Div.lean` (`rootMultiplicity`).
- Verified absent in our mathlib copy: Brouwer fixed point, Kakutani set-valued fixed point, Perron–Frobenius, any game theory, any economics. Consequence: general-equilibrium existence and the welfare theorems are out of scope for this plan; input-output/von Neumann growth is out of scope.
- `#print axioms` is the gate, not exit code: an unchecked `sorry` only warns and leaves exit status 0.

## Primary source for Phase A

Ricardo, *On the Principles of Political Economy and Taxation* (1817), ch. VII "On Foreign Trade", text at `https://www.marxists.org/reference/subject/economics/ricardo/tax/ch07.htm`. The three sentences the code encodes:

> "England may be so circumstanced, that to produce the cloth may require the labour of 100 men for one year; and if she attempted to make the wine, it might require the labour of 120 men for the same time."

> "To produce the wine in Portugal, might require only the labour of 80 men for one year, and to produce the cloth in the same country, might require the labour of 90 men for the same time."

> "Thus England would give the produce of the labour of 100 men, for the produce of the labour of 80."

## Method (from the Lean community's own docs, applied here)

- API discovery is a local `search_files` pass over `.lake/packages/mathlib/Mathlib` first: it is offline, exact, and version-matched to our pin. Web search (`leansearch.net`, mathlib docs) second. Community practice on proofassistants.SE agrees: `#library_search` finds more when you restate the goal into canonical form, and practitioners rotate `exact?`/`apply?`/`library_search`/LeanSearch rather than trusting one.
- One declaration per edit, checked with `lake env lean Econ/Ricardo.lean`, never a batch of five uncompiled theorems. Compile time after mathlib is cached is tens of seconds.
- Project stays standalone, per `https://mathlib.org/contribute/index.html`: economics is outside what mathlib treats as its remit, and the documented route for off-remit areas is a separate repo depending on mathlib (their cited precedent is `vihdzp/combinatorial-games`). Same page states that LLM-produced PRs are closed without comment and that AI use must be disclosed — if we ever upstream a lemma (Descartes-bound work in Phase B is the only plausible candidate), that disclosure and a human author who can defend every design decision are required. Not part of this plan's scope.
- Full `leanblueprint` / LeanProject template (`https://github.com/leanprover-community/LeanProject`) is deferred. It costs Python + pygraphviz + CI and pays off with multiple contributors. `docs/ledger.md` plus `scripts/check.sh` gives us the same audit trail for two people. Revisit when Phase B is staffed or we go public.

---

## Phase A — Ricardo (expand now)

### Task A1: Register the Econ library so the build actually sees it

**Objective:** `lake build` compiles and checks everything in `Econ/`; today it does not.

**Files:**
- Modify: `lakefile.toml` (currently `defaultTargets = ["Livetest"]`, no `Econ` lib)
- Create: `Econ.lean`
- Move: `Econ/DebtBands.lean` → `drafts/DebtBands.lean` (a broken draft on a hunch; kept out of the build, never deleted)
- Delete: `Econ/Ricardo.lean` (superseded by A2; its failure mode is recorded in Corrections)

**Step 1: Move the draft and drop the old file**

```bash
cd ~/.local/share/lean-math/mathlib-lab
mkdir -p drafts && mv Econ/DebtBands.lean drafts/DebtBands.lean && rm -f Econ/Ricardo.lean
```

**Step 2: Create `Econ.lean`**

```lean
import Econ.Ricardo
```

**Step 3: Edit `lakefile.toml`** — replace the `defaultTargets` line and append the library:

```toml
defaultTargets = ["Livetest", "Econ"]
```

```toml
[[lean_lib]]
name = "Econ"
```

**Step 4: Commit the skeleton (empty lib is fine; A2 lands the content)**

```bash
git add lakefile.toml Econ.lean drafts/DebtBands.lean
git commit -m "chore: register Econ lean library, quarantine debt-dynamics draft"
```

**Verification:** `lake build` → `Build completed successfully`. `Econ.lean` importing a not-yet-existing module will fail, so A1 and A2 commit together if needed; expected intermediate state is one red build between them, and that is the only tolerated red.

### Task A2: The model, the two theorems, Ricardo's table

**Objective:** `Econ/Ricardo.lean` compiles with the general mechanism plus its instantiation on the 1817 numbers, no `sorry`.

**Files:** Create: `Econ/Ricardo.lean`

**Step 1: Write the file.**

```lean
import Mathlib

/-!
# Ricardo's comparative advantage, production side

Source: David Ricardo, *On the Principles of Political Economy and Taxation*
(1817), ch. VII "On Foreign Trade". Two results, both purely algebraic:

1. `labourSaving` — the reallocation Ricardo's numbers perform: with the
   comparative-advantage ordering in force, moving labour from English wine to
   English cloth and from Portuguese cloth to Portuguese wine, in the exact
   proportion that leaves cloth output untouched, strictly raises wine output.
2. `mutualGain` — the terms-of-trade interval. A 1-for-1 exchange is mutually
   beneficial exactly when it sits strictly between the two countries' autarky
   cost ratios, and Ricardo's own table puts it there.

Deliberately absent: any claim about absolute advantage, any claim that
"each country does what it is best at", any welfare aggregation. Ricardo's
chapter needs none of them.
-/

namespace Ricardo

/-- The technology. Unit labour requirements in men per year, country 1 =
England, country 2 = Portugal, `C` = cloth, `W` = wine. `h_ca` is comparative
advantage stated the way the numbers force it: England's cloth is relatively
cheaper in wine terms. Every field is explicit on purpose — the earlier draft
used `variables` plus a `def` and Lean could not synthesize the implicits. -/
structure Table where
  a₁C a₁W a₂C a₂W : ℝ
  h₁C : 0 < a₁C
  h₁W : 0 < a₁W
  h₂C : 0 < a₂C
  h₂W : 0 < a₂W
  h_ca : a₁C * a₂W < a₂C * a₁W

/-- **The 1817 reallocation.** Country 1 shifts `δ` labour out of wine and into
cloth; country 2 shifts `δ' = δ · a₂C / a₁C` out of cloth and into wine. World
cloth output is exactly unchanged, world wine output strictly rises. -/
theorem labourSaving (T : Table) (δ : ℝ) (hδ : 0 < δ) :
    let δ' := δ * T.a₂C / T.a₁C
    (δ / T.a₁C - δ' / T.a₂C = 0) ∧ (0 < -δ / T.a₁W + δ' / T.a₂W) := by
  intro δ'
  refine ⟨by field_simp [T.h₁C.ne', T.h₂C.ne']; ring, ?_⟩
  have key : 0 < δ * (T.a₂C * T.a₁W - T.a₁C * T.a₂W) := by
    have h : 0 < T.a₂C * T.a₁W - T.a₁C * T.a₂W := by linarith
    exact mul_pos hδ h
  field_simp [T.h₁C.ne', T.h₁W.ne', T.h₂C.ne', T.h₂W.ne']
  nlinarith

/-- England's side of the interval. It holds `Q` units of cloth from full
specialization, exports `x`, receives `t · x` wine. The resulting bundle cannot
be produced at home with the labour that produced `Q` whenever `t` exceeds
England's autarky cost ratio `a₁C / a₁W`. -/
theorem england_strictGain (T : Table) (Q x t : ℝ) (hQ : 0 < Q) (hx : 0 < x)
    (ht : T.a₁C / T.a₁W < t) :
    ¬ (T.a₁C * (Q - x) + T.a₁W * (t * x) ≤ T.a₁C * Q) := by
  intro h
  have h2 : T.a₁W * t ≤ T.a₁C :=
    le_of_mul_le_mul_right (by nlinarith [h]) hx
  have h3 : t ≤ T.a₁C / T.a₁W := (le_div_iff T.h₁W).mpr h2
  linarith

/-- Portugal's side. It holds `R` units of wine, exports `t · z` to import `z`
cloth. Unattainable at home whenever `t` is below Portugal's autarky cost ratio. -/
theorem portugal_strictGain (T : Table) (R z t : ℝ) (hR : 0 < R) (hz : 0 < z)
    (ht : t < T.a₂C / T.a₂W) :
    ¬ (T.a₂C * z + T.a₂W * (R - t * z) ≤ T.a₂W * R) := by
  intro h
  have h2 : T.a₂C ≤ T.a₂W * t :=
    le_of_mul_le_mul_right (by nlinarith [h]) hz
  have h3 : T.a₂C / T.a₂W ≤ t := (div_le_iff T.h₂W).mpr h2
  linarith

/-- The interval is not empty, and the non-emptiness *is* comparative advantage. -/
theorem interval_nonempty (T : Table) : T.a₁C / T.a₁W < T.a₂C / T.a₂W := by
  rwa [div_lt_div_iff T.h₁W.ne' T.h₂W.ne']

/-- **Mutual gain.** Any terms of trade `t` strictly between the two autarky
cost ratios leaves both countries with bundles unattainable at home. -/
theorem mutualGain (T : Table) (Q R x z t : ℝ) (hQ : 0 < Q) (hR : 0 < R)
    (hx : 0 < x) (hz : 0 < z)
    (ht₁ : T.a₁C / T.a₁W < t) (ht₂ : t < T.a₂C / T.a₂W) :
    ¬ (T.a₁C * (Q - x) + T.a₁W * (t * x) ≤ T.a₁C * Q) ∧
    ¬ (T.a₂C * z + T.a₂W * (R - t * z) ≤ T.a₂W * R) :=
  ⟨england_strictGain T Q x t ht₁, portugal_strictGain T R z t ht₂⟩

/-- Ricardo's literal table, ch. VII. England: cloth 100 men/year, wine 120.
Portugal: cloth 90, wine 80. -/
def ricardo1817 : Table where
  a₁C := 100
  a₁W := 120
  a₂C := 90
  a₂W := 80
  h₁C := by norm_num
  h₁W := by norm_num
  h₂C := by norm_num
  h₂W := by norm_num
  h_ca := by norm_num

/-- Autarky cost of one unit of cloth, in units of wine: England 5/6,
Portugal 9/8. Ricardo's own numbers, checked. -/
example : ricardo1817.a₁C / ricardo1817.a₁W = (5 : ℝ) / 6 := by norm_num
example : ricardo1817.a₂C / ricardo1817.a₂W = (9 : ℝ) / 8 := by norm_num

/-- "Thus England would give the produce of the labour of 100 men, for the
produce of the labour of 80": the 1-for-1 exchange sits strictly inside the
mutual-gain interval. -/
theorem ricardo_one_for_one_inside :
    ricardo1817.a₁C / ricardo1817.a₁W < (1 : ℝ) ∧
    (1 : ℝ) < ricardo1817.a₂C / ricardo1817.a₂W := by
  norm_num

/-- The chapter's conclusion, machine-checked on the 1817 numbers and a 1-for-1
exchange: neither country could have gotten these bundles at home. -/
theorem ricardo_trade_beats_autarky (Q R x z : ℝ) (hQ : 0 < Q) (hR : 0 < R)
    (hx : 0 < x) (hz : 0 < z) :
    ¬ (ricardo1817.a₁C * (Q - x) + ricardo1817.a₁W * (1 * x) ≤ ricardo1817.a₁C * Q) ∧
    ¬ (ricardo1817.a₂C * z + ricardo1817.a₂W * (R - 1 * z) ≤ ricardo1817.a₂W * R) :=
  mutualGain ricardo1817 Q R x z 1 hQ hR hx hz
    (by norm_num) (by norm_num)

#print axioms labourSaving
#print axioms mutualGain
#print axioms interval_nonempty
#print axioms ricardo_trade_beats_autarky

end Ricardo
```

**Step 2: Check it**

Run: `lake env lean Econ/Ricardo.lean`
Expected: no `error`, no `warning: declaration uses 'sorry'`; four `depends on axioms:` lines. Ordered-field algebra plus real literals normally lands on `[propext, Classical.choice, Quot.sound]`; anything with extra axioms, or any `sorryAx`, is a defect to fix, and whatever prints goes into `docs/ledger.md` verbatim.

**Step 3: Commit**

```bash
git add Econ/Ricardo.lean Econ.lean lakefile.toml
git commit -m "feat(ricardo): labour-saving transfer and terms-of-trade interval, instantiated on Ricardo 1817 ch. VII"
```

### Task A3: The audit script

**Objective:** one command that runs every quality-bar row, so a future session cannot declare victory early.

**Files:** Create: `scripts/check.sh`

```bash
#!/usr/bin/env bash
# Run every Lean verification gate. Any failure exits non-zero.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0

echo "== build =="
lake build || fail=1

echo "== forbidden declarations (expect none) =="
grep -rn 'sorry\|admit\|^axiom ' Econ/ && fail=1

echo "== axiom ledger =="
for f in Econ/*.lean; do lake env lean "$f" 2>&1 | grep 'depends on axioms'; done
lake env lean Econ/*.lean 2>&1 | grep -q sorryAx && { echo "SORRY IN AXIOMS"; fail=1; }

echo "== done =="
exit $fail
```

Run: `chmod +x scripts/check.sh && scripts/check.sh; echo "exit=$?"`
Expected: build success line, no forbidden hits, four axiom lines, `exit=0`.

Commit: `git add scripts/check.sh && git commit -m "chore: verification gate for Econ proofs"`

### Task A4: The axiom ledger doc

**Objective:** `docs/ledger.md` records, for each public declaration, its hypotheses and the axioms the kernel reported. This is the artifact that makes the formalization useful in an argument: the reader sees exactly which assumption bought which conclusion.

**Files:** Create: `docs/ledger.md`. Fill the axiom column from real `check.sh` output, never from expectation.

```markdown
# Declaration ledger

| Declaration | Hypotheses it needs | Axioms reported by `#print axioms` |
|---|---|---|
| `Ricardo.labourSaving` | positive unit labour requirements; `h_ca`; δ > 0 | |
| `Ricardo.england_strictGain` | Q, x > 0; t > autarky ratio | |
| `Ricardo.portugal_strictGain` | R, z > 0; t < autarky ratio | |
| `Ricardo.interval_nonempty` | positivity; `h_ca` | |
| `Ricardo.mutualGain` | conjunction of the two side results | |
| `Ricardo.ricardo_one_for_one_inside` | Ricardo's table only | |
| `Ricardo.trade_beats_autarky` | Q, R, x, z > 0 | |
```

Commit: `git add docs/ledger.md && git commit -m "docs: axiom ledger for Phase A"`

### Task A5: Negative control

**Objective:** prove the formalization is not vacuous, i.e. the same file rejects a false claim.

**Files:** Create: `Econ/NegativeControl.lean`, add `import Econ.NegativeControl` to `Econ.lean`.

```lean
import Econ.Ricardo

namespace Ricardo.NegativeControl

/-- Absolute advantage is *not* enough: swap the table so Portugal needs fewer
men for both goods and the comparative-advantage ordering fails for England.
This is the strawman reading of ch. VII, and it is refuted by `interval_nonempty`
having no instance here. -/
theorem no_comparative_advantage : ¬ ((100 : ℝ) * 80 < (90 : ℝ) * 120 → False → False → False) :=
  fun h => absurd (by norm_num : ¬((100 : ℝ) * 80 < (90 : ℝ) * 120 → False → False → False)) h
```

Expected after writing: this specific encoding is a placeholder the implementer must replace with the honest control, which is: state `ricardo_swapped` where the CA inequality is reversed and check `interval_nonempty` becomes unprovable-instantiable, i.e. `by norm_num` fails on the reversed ratio comparison. Prove the decidable fact `¬ ((90 : ℝ) * 80 < (100 : ℝ) * 120 → False)`... Concretely, the required check is that `norm_num` proves the *negation* of the reversed ordering, which is what makes the strawman version fail to instantiate:

```lean
/-- With Portugal cheaper in both goods *and* the ratios ordered the other way,
Ricardo's conclusion has no support: the reversed ordering is simply false. -/
theorem reversed_ordering_is_false : ¬ ((90 : ℝ) * 80 < (100 : ℝ) * 120) := by norm_num
```

Delete the placeholder, keep `reversed_ordering_is_false`, plus a second control showing the direction matters:

```lean
/-- Direction check: England's ratio really is the smaller one. -/
theorem england_ratio_smaller : (100 : ℝ) / 120 < (90 : ℝ) / 80 := by norm_num
```

Run: `lake env lean Econ/NegativeControl.lean` → exit 0, no sorry.
Commit: `git add Econ/NegativeControl.lean Econ.lean && git commit -m "test(ricardo): negative and direction controls"`

### Task A6: Phase A audit

Re-run every Quality bar row, tick the tracker, write the verdicts. Fix whatever fails, no new theorems in this task. Commit: `git commit -m "chore: Phase A audit"` — amend `docs/ledger.md` in it if the axiom column drifted.

---

## Later phases (one row each; expand only when it becomes current)

| Phase | Deliverable | Completion gate |
|---|---|---|
| B1 | Pin a published reswitching example with explicit coefficients (two capital goods minimum: arXiv 1907.01189 proves one capital good makes reswitching impossible, so single-capital examples are out). Candidate sources: Sraffa PCGB 1960 §XVIII, Pasinetti 1966, arXiv 1907.01189's own construction | coefficients written down with citation, and each technique's price polynomial `p_i(r)` derived by hand and agreed |
| B2 | Python precheck: for the pinned example, compute cost curves, list switch points, confirm a genuine A→B→A reswitching | script in `scripts/precheck_b.py` printing at least two switch rates with technique labels |
| B3 | Formalize: technique price functions as `Polynomial ℝ`, cost-minimality as an ordering, switch points as roots | `lake build` green, `Econ/Reswitching.lean`, no `sorry` |
| B4 | Bound the switch count with Descartes (`Algebra/Polynomial/RuleOfSigns.lean`, `Data/List/SignVariations.lean`): number of switches ≤ sign variations of the difference polynomial | theorem compiled, ledger row written |
| B5 | Numeric witness verification on ℚ with `norm_num`/`decide`: exhibit rates where the cheaper technique is A, then B, then A again | one closed theorem, no `sorryAx` |
| C | Build on published game theory rather than reinventing: Lyu–Li Scarf→Brouwer→mixed Nash (arXiv 2607.05987), `math-xmum/Brouwer`, `wpoverman/lean4-game-theory` | decision note in `docs/ledger.md` on which dependency we take and at which toolchain |
| D | Audit the existing praxeology formalization: arXiv 2606.18292 with repo `rafkom72/praxeology-lean`; classify which derived "law" needs which non-praxeological premise | a table of derived proposition → extra premise, with the file and line in their repo |
| E | Mises 1920 / Hayek 1945 as message-dimension lower bounds: Mount–Reiter, *The informational size of message spaces*, JET 8(2):161–192 (1974); Hurwicz–Reiter 2006 | scope note only; feasibility verdict before any Lean is written |

---

## Risks, tradeoffs, open questions

- `div_lt_div_iff`, `le_div_iff`, `div_le_iff`, `le_of_mul_le_mul_right` signatures are the likeliest friction in A2. If one is stated differently in v4.36.0, use the `₀` variant (nonzero rather than positive hypotheses) or search locally for the real name. Record the substitution in Corrections; do not paper over it with `sorry`.
- The theorem names encode production-side results only. If a later reader wants "gains from trade" in the consumption sense (utility comparisons), that is a different theorem requiring preferences, and this file must not be stretched to imply it.
- Ricardo's own chapter raises labour mobility across countries explicitly (it would be better for English capitalists if cloth were made in Portugal; the numbers work because capital and labour do not move). Our model encodes that as labour immobility by construction: endowments never move. Recorded here so the encoding is not mistaken for an accident.
- The Phase B example choice decides whether B4 is a theorem or a computation. A small enough example lets `decide` do everything and the Descartes bound becomes decoration; a large one makes the bound the interesting result. Pick after B2, before B3.
- Phase C/D depend on other people's unfinished libraries at toolchains we do not control; budget for a toolchain fork, which costs another ~7G of mathlib. Disk is at 86% used with 554G free.

## Corrections

- Quarantined draft `drafts/DebtBands.lean` (debt/income recursion). Its premises came from a hunch that was never asserted as a claim, and the standard recursion makes "never converge" false unconditionally: the system has a knife-edge fixed point, divergence above it, convergence below. Re-enters only as a question with named quantities. `drafts/` is outside the build on purpose.

- Phase A prep: first draft of `Econ/Ricardo.lean` failed with `don't know how to synthesize implicit argument a₂B` at `ComparativeAdvantage T`. Cause: `variables` at namespace scope plus a `def` over four implicit reals; the structure then referenced unbound variables.
- Structure field lists do not group: writing `a₁C a₁W a₂C a₂W : ℝ` as structure fields made the *first* field a Pi type and produced a wall of implicit-synthesis errors. Every field needs its own `name : type` line.
- A structure's field accessors are not local hypotheses. `T.h_ca` is invisible to `linarith`/`nlinarith` while only `T : Table` is in context. Final design passes the economic hypothesis as an explicit theorem argument, which is also what makes the ledger readable.
- v4.36.0 has no `le_div_iff`, `div_le_iff`, or `div_lt_div_iff` for fields. Do not look for them: `field_simp at h ⊢` followed by `nlinarith` clears ratio hypotheses without any named lemma.
- `module` plus private `import Mathlib` plus `public section` gives `Unknown constant Real` with the note "A public declaration `Real` exists but is imported privately". Use `public import Mathlib`.
- Putting `public section` *inside* `namespace` unbalances the file (`Unexpected name ... after end: the current section is unnamed`). It goes at file scope, before the namespace.
- `#print axioms` reports `sorryAx` for any declaration that failed to elaborate. That is how a broken edit surfaces in the ledger, and it is why the gate greps for `sorryAx` rather than trusting exit codes.
- `norm_num` will not reduce structure projections of a `def` (`ricardo1817.a₁C / ricardo1817.a₁W`). The `Table` structure was dropped entirely: it bought nothing, since every application passed fields explicitly. Ricardo's coefficients now appear as literals traceable to the source text.
- First negative control was itself false (it negated a true implication, consequent true). Honest control: with the technology reversed, exhibit the traded bundle as *attainable* at home. Control statements need checking too.
- Task A5 deviation: controls live in `Econ/Ricardo.lean` next to what they control, not in `Econ/NegativeControl.lean`.
- Dead ends worth not repeating: `lake new <path> math` takes a package name, not a path; the `econlib.org` Ricardo chapter URL 404s, `marxists.org/reference/subject/economics/ricardo/tax/ch07.htm` is the working text.

### Phase B corrections (2026-12-02, after B1-B3)

- **My "sparsest reswitching pair" claim was broken by adversarial review, and the reviewer's counterexample checked out under independent exact arithmetic.** Root cause was structural, not numerical: the sampler drew produced inputs with `k = rng.randint(1, max_in)`, forcing at least one produced input per process, so it could never emit total sparsity below 6. Reswitching exists at total sparsity 3. Fixed to `randint(0, max_in)`.
- Second real defect in `scripts/precheck_b.py`: `Sturm.roots_in` used the V-drop, which has `(lo, hi]` semantics, while its docstring claimed an open interval. A root pinned exactly at the Perron bound `1/ρ` was therefore counted. Endpoint roots are now removed explicitly. Harmless for the accepted pair, fatal in principle.
- Attributions pinned (and two of mine corrected). The one-capital-good impossibility result is Bruno–Burmeister–Sheshinski, QJE 80(4) 1966, p. 536, and the switch-point bound is the same paper p. 542: at most `n` switch points between two techniques in an `n`-sector model. My earlier "Mirrlees 1969, bound 2n−1" could not be verified to exist in any index and is dropped; "Samuelson, A Censure of the Neo-Ricardians" likewise, the real companion piece being "A Summing Up", QJE 80(4) 568-583. Both BBS quotes are reached through Milana's open arXiv PDF (1907.01189), i.e. secondary, primary paywalled.
- Sraffa's own reswitching chapter (XII, pp. 96-104) prints **no** coefficient table: it is verbal plus Fig. 8. The printed classics with explicit numbers are two-sector machine-plus-corn (`δ = 1`) reproductions, or dated-labour.
- **B3 pivot, for elegance.** Dropped my invented 3-good circulating pair from the Lean file and formalized a published dated-labour example instead: A = (2,7,1), B = (8,2,2), Fratini MPRA 87306 footnote 6, attributed there to Samuelson 1966 p. 569 and Harcourt 1972 pp. 151-52. Six integers, switch points exactly `R = 2` and `R = 3`, and because there are no inter-industry inputs the entire Perron-Frobenius/admissibility layer disappears. The circulating pair stays in `scripts/` as a candidate for a later file where that layer is load-bearing.
- Lean API, new: `public import` is only legal in a file with a `module` header. Sign analysis of a product of three compound factors defeats `nlinarith` reliably; restating each factorization so that **every factor is positive** on the branch and closing with `mul_pos` + `linarith` removed all tactic guessing, and it reads better. A division-free negative control (`affine_one_crossing_only`) beats the interpolation identity I first wrote, which needed `field_simp` on a denominator and then could not close.
- **The Sturm endpoint fix was wrong the first time, and only a planted test caught it.** I fixed `roots_in` by subtracting a root at *either* endpoint and committed it without re-running the search. The re-run (driven by a review, not by me) self-flagged `COUNTS DISAGREE`. Planted cases (`scripts/test_sturm.py`, 14 cases: roots placed deliberately at `lo`, at `hi`, at both, double roots, triple roots, no real roots) showed the V-drop already excludes `lo` and already includes `hi`, so subtracting at `lo` was a second bug — the both-endpoints case returned **−1**. Rule: a root counter that has never seen a root placed on purpose is not a counter, and a fix to a numeric routine is not done until the routine has been re-run and a planted case covers the exact failure.
- With the counter correct, the candidate that tripped the flag is fully explained: its cost-difference roots are `10, 5/2, 2, 2` — a **double** root sitting exactly on the admissibility bound `1/ρ = 2`. Zero switches inside the interval, which is what the price sweep had said all along. `numpy.roots` had printed `2.0` and I had read that as "endpoint root, harmless" instead of "no interior root at all".
- **Minimality in the circulating-capital model is total sparsity 2, not 3.** Independent review enumerated 15,114,600 unordered technique pairs and produced 8 reswitching witnesses at total sparsity 2 (one technique with a single self-loop in the wage-good process, the other with a single input from another good, the rest labour-only), and proved sparsity 1 impossible analytically. The sparsity-3 pair I had accepted contains a self-loop in a process that never feeds the wage good: deleting that coefficient leaves the comparison untouched, which is why 3 was never minimal.
- **And that whole family is economically degenerate.** Under the wage-good-self-loop technique, commodity 0 is basic; under the rival it is basic in nothing — the two techniques do not form one system in Sraffa's sense, and "cheaper at both ends" partly reflects a basic wage good being compared against a non-basic one. Required hypothesis before any circulating-capital example is formalized: **the wage good is basic in every technique under comparison** (equivalently each input matrix has a cycle through node 0, so `p₀(φ)` diverges as `φ → 1/ρ(A)`); the stronger clean version is indecomposable `A` for every technique. This kills all 8 sparsity-2 witnesses and my sparsity-3 pair while leaving genuine reswitching possible.
- Practice gap, named: I committed a fix to `precheck_b.py` and did not re-run it. The reviewer's run of the committed code is what surfaced it. Re-run after editing, always, before calling an artifact done.
- **Correction to the correction: the endpoint sign was a symptom, the real bug was counting on a polynomial with multiple roots.** My second fix (subtract only at `hi`) passed the 14-case planted suite and *still* returned 2 for the real candidate. Root cause: Sturm's theorem assumes endpoints that are not roots, and an endpoint-adjacent correction is only legal for simple roots — so a **double** root sitting exactly at the Perron bound inflated the count regardless of endpoint bookkeeping. Fix: count on the square-free part `p / gcd(p, p')`, which has the same distinct roots all simple (needs exact `poly_divmod`/`poly_gcd` over `Fraction`). The planted suite went to 20 cases, adding multiple roots at `lo`, at `hi`, both, and the real polynomial itself; 20/20 pass and the flagged candidate now correctly reports 0. Lesson: **a test suite written before you understand the failure mode is not a gate.** 14 passing cases coexisted with the bug that mattered, because I planted only simple roots at endpoints — and multiple roots at the bound are the *normal* case in this search, since that bound is where a self-substituting sector saturates.

## Phase C: game theory — dependency decision, taken 2026-12-02

**Decision: do not depend on the external Scarf/Brouwer/Nash library for von Neumann.**
Grep of *our own pinned* mathlib source (`.lake/packages/mathlib/Mathlib`,
`leanprover-community/mathlib4` @ `fc4f59e5`, Lean `v4.36.0`) turned up machinery the
Phase C survey had missed, and it is decisive.

- FACT: `Mathlib/Topology/Sion.lean` exists, by Antoine Chambert-Loir and Anatole
  Dedecker (2025), following Komiya (1988). Its module docstring says outright: *"As a
  particular case, one get the von Neumann theorem where `f` is bilinear and `E`, `F` are
  finite dimensional."*
- FACT, the statement we would instantiate (`Sion.exists_isSaddlePointOn`, :544): for
  `[TopologicalSpace E] [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]` (same for `F`), sets `X : Set E`, `Y : Set F`, `f : E → F → ℝ`,
  given `X.Nonempty`, `Convex ℝ X`, `IsCompact X`,
  `∀ y ∈ Y, LowerSemicontinuousOn (f · y) X`, `∀ y ∈ Y, QuasiconvexOn ℝ X (f · y)`,
  `Convex ℝ Y`, `Y.Nonempty`, `IsCompact Y`,
  `∀ x ∈ X, UpperSemicontinuousOn (f x ·) Y`, `∀ x ∈ X, QuasiconcaveOn ℝ Y (f x ·)`, it
  yields `∃ a ∈ X, ∃ b ∈ Y, IsSaddlePointOn X Y f a b`. Also present: `Sion.minimax`
  (:341) and `Sion.minimax'` (:450) in `⨅ ⨆`-equality form,
  `Sion.DMCompletion.exists_isSaddlePointOn` (:505), `Sion.exists_isSaddlePointOn'` (:407).
- FACT: `Mathlib/Order/SaddlePoint.lean:47` —
  `def IsSaddlePointOn (a : E) (b : F) : Prop := ∀ x ∈ X, ∀ y ∈ Y, f a y ≤ f x b`, with
  `swap_left`, `swap_right`, `isSaddlePointOn_value`. The definition deliberately does
  *not* require `a ∈ X` or `b ∈ Y`; Sion returns membership separately, which is what we want.
- FACT: simplex machinery exists. `Mathlib/Analysis/Convex/StdSimplex.lean:39`
  `def stdSimplex : Set (ι → 𝕜) := { f | (∀ x, 0 ≤ f x) ∧ ∑ x, f x = 1 }` — the point-set
  mixed-strategy set — with `convex_stdSimplex` (:48), `isCompact_stdSimplex` (:217),
  `isClosed_stdSimplex` (:208), `single_mem_stdSimplex` (:93, pure strategies as vertices),
  `mem_Icc_of_mem_stdSimplex`, `stdSimplex_fin_two`,
  `stdSimplexHomeomorphUnitInterval`, `isPathConnected_stdSimplex`,
  `convexHull_basis_eq_stdSimplex`. CAUTION: these carry
  `@[deprecated StdSimplex +typeChanged (since := "2026-08-29")]`, pointing at
  `structure StdSimplex (R) [LE R] [AddCommMonoid R] [One R] (X)` in
  `Geometry/Convex/ConvexSpace/Defs.lean:60` — the *formal* convex-combination simplex,
  arguably the more honest model of a mixed strategy. Which representation to build on is
  the one open design choice, and it is a spike, not an argument (C0 below).
- FACT: no `Brouwer`, no `Kakutani`, no `Nash`, no simplex fixed point in this pin
  (`grep -rlE "theorem [A-Za-z_.]*Brouwer"` → 0 files). Nash equilibrium existence is
  therefore still *not* available on-pin.

The two halves of Phase C separate cleanly: **von Neumann minimax, strict determinacy and
Yao are standalone and on-pin via Sion; Nash needs Brouwer, which we do not have.**

The external library, for the record: `github.com/math-xmum/Brouwer` — Lyu & Li's code,
whose README cites arXiv:2607.05987 and vice versa. Pins `lean-toolchain` =
`leanprover/lean4:v4.35.0` and mathlib `v4.35.0`, one toolchain version *behind* our
`v4.36.0`. `lakefile.lean`: `package «Gametheory»`, `lean_lib «Gametheory»` with
`allowNonModules := true`, roots `#[GameTheory]`. Headline declarations:
`IndexedLOrder.Scarf` (`Scarf.lean:2164`), `Brouwer` (`Brouwer.lean:737`),
`Brouwer_Product` (`Brouwer_product.lean:664`), `ExistsNashEq` (`Nash.lean:488`); API
`FinGame`, `mixedS`, `mixedNashEquilibrium`, `Gametheory.finiteSimplex`, with
`example (G : FinGame) : ∃ σ : G.mixedS, G.mixedNashEquilibrium σ := ExistsNashEq G`.
Combining libraries across a mathlib version gap is a coin flip in Lean: it would mean
pinning this workspace *down* to `v4.35.0` (another ~7 GB mathlib fetch) and re-verifying
Ricardo and Reswitching against it, or porting ~3,000 lines of their code forward. Neither
is justified while the minimax half is free.

### Revised Phase C steps

- **C0 (spike, throwaway, `drafts/`)**: ~20 lines answering one question — which simplex
  representation typechecks cleanly against Sion's `Set E` / `Convex ℝ X` / `IsCompact X`
  shape: the deprecated `stdSimplex` set of functions, or `StdSimplex ℝ (Fin n)` plus a
  `Set.range` compact-image argument. Records the deprecation-warning cost of each.
- **C1**: `Econ/Minimax.lean` — payoff `A : Fin m → Fin n → ℝ`,
  `μ p q = ∑ i j, p i * A i j * q j`; prove it continuous and affine in each argument
  (hence quasiconcave/convex), feed `Sion.exists_isSaddlePointOn`, read off
  `⨅ p, ⨆ q, μ p q = ⨆ q, ⨅ p, μ p q`.
- **C2**: strict determinacy — the value is *attained* on both sides, not an ε-gap.
- **C3**: Yao as a corollary: minimax over distributions equals max-min over pure
  strategies, since every distribution is a convex combination of point masses
  (`single_mem_stdSimplex`, `convexHull_basis_eq_stdSimplex`).
- **C4**: Myerson scoring rules — **still gated** on the primary text; the mechanism-design
  content is the expensive part, not the fixed point.
- **C5 (deferred, not abandoned)**: Nash existence. Options ranked: (1) watch whether
  theirs or mathlib closes the gap; (2) a *separate* workspace pinned to `v4.35.0`
  depending on their library, accepting the ~7 GB and a re-verification run; (3) port their
  `Brouwer.lean` forward. Deferring with the reason recorded is what this plan asked for.

### Phase C correction

This plan's survey concluded "mathlib has essentially no economics/game theory", and the
half of that about fixed points stands (Brouwer, Kakutani, Nash: zero files). The other
half was wrong in a way that would have cost the phase: `Mathlib/Topology/Sion.lean` *is*
the von Neumann minimax theorem, in our pin, with the mixed-strategy simplex already proven
convex and compact three files over. The error came from grepping for applied vocabulary
("Nash", "game", "equilibrium") instead of structural vocabulary ("saddle", "minimax",
"quasiconvex"). Rule: **search mathlib by the mathematical structure you need, never by
the applied name you would give it.**

## Strategy pivot, 2026-12-02 evening: the field is not empty, and C1 is cancelled

An independent review fan-out (`deleg_7546c964`) reported that formalized economics already
has serious libraries. I did not take its word; I opened the sources.

- FACT, verified by me at `arXiv:2606.16144` (Bei, Ma, Jing, Fu, Tang; EC'26 AI-EconCS
  workshop), §2.2 verbatim: *"Representative completed formalizations include Arrow's
  theorem, Gibbard–Satterthwaite, Zermelo-style determinacy, linear-programming strong
  duality and Farkas' lemma, minimax via Loomis' theorem, the Brouwer, KKM, and Scarf
  fixed-point theorems, VCG mechanisms, Myerson's optimal auction, Gale–Shapley's
  deferred acceptance algorithm, the cut-and-choose procedure and dubins-spanier procedure
  for cake cutting, and the existence of EFX allocations for two agents. At the snapshot
  described in this paper, EconCSLib contains over 40,000 lines of Lean code and over
  1,300 theorems/lemmas, without any additional axioms."* Repo
  `github.com/gametheoryinlean/EconCSLib`.
- FACT, verified: a second, independent library of the same name — `arXiv:2606.13306`
  (Garg), 20 formalized papers plus shared libraries for probability, auctions, matching
  markets and social choice; repo `github.com/nikhgarg/EconCSLib`. The first paper has a
  §1.2 "Concurrent Work" section acknowledging the other. Also cited there:
  `dominikpeters/socialchoicelean`, `mixedmatched/formalizing-game-theory`,
  `vihdzp/combinatorial-games`, Holliday–Norman–Pacuit voting theory in Lean,
  Caminati–Kerber–Lange–Rowat auction verification (EC'15).
- FACT, checked at `raw.githubusercontent.com/.../lean-toolchain`: BOTH EconCSLib repos pin
  `leanprover/lean4:v4.30.0` (Garg's `v4.30.0-rc2`) against our `v4.36.0`. Six toolchain
  versions behind. So "just depend on EconCSLib" costs what the Lyu–Li option cost at
  C5. Cross-pin interop, not existence, is the real bottleneck in this subfield.
- FACT, verified: **Nisan–Segal, "The communication requirements of efficient
  allocations and supporting prices", *JET* 129 (2006) 192–224** (ScienceDirect
  S0022053105000311), abstract: *"any communication finding a value-maximizing allocation
  in a private-information economy must also discover supporting prices (in general
  personalized and nonlinear). In particular, to allocate L indivisible items between two
  agents, a price must be revealed for each of the 2^L − 1 bundles... hence
  exponential."* This is the exact formal content of the calculation-problem claim, already
  a theorem.
- UNVERIFIED (reviewer-supplied, not yet confirmed by me): Mount–Reiter (1974) *JET*
  8(2):161–192; Jordan (1982) *JET* 28(1):1–18. My own remembered anchors
  (Hurwicz, Groves–Hurwicz 1977, Reiter 2001) were flagged as memory, and one was the
  wrong shape for the claim. Nisan–Segal is the right target.

**C1 `Econ/Minimax.lean` is cancelled.** Sion already *is* von Neumann and EconCSLib
already has minimax; it was a ~50-line instantiation dressed as a step. Nash is not
blocked on my pin alone either — Brouwer/KKM/Scarf exist there, on a stale pin.

**Still unoccupied, as an observation rather than a consolation:** both EconCSLibs are
EconCS — mechanism design, social choice, matching, auctions, fair division. Neither
touches capital theory, distribution or classical political economy. That is the branch
this corpus already sits in.

### Paper 1 ~~(target)~~ **CANCELLED 2026-12-02 late evening**: an impossibility that the type signature already assumes

Dead for four reasons, in the section "Strategy decision ... Paper 1 cancelled, artifact first"
at the end of this file. Read that before reviving it: the direction of axiom-setting was
inverted (`∀ I ∈ A` gets *weaker* as you add hypotheses to `A`), `index : Technique → ℝ`
forbids seeing `R` by typing, and the prose claim is already in Asaf, SSRN 7559682
(385 pp., written 18 Jun 2026).

*Capital-intensity indices: an impossibility.* Not "Fratini formalized", which is a
checkmark on a 2018 note. The statement is a `forAll`: no real-valued index of a technique,
continuous and a function of the labour coefficients alone, ranks techniques in the order
cost-minimization selects them at every interest factor — and no such index extends the
two-date average period of production. Reswitching is the witness: an index would need
`I(A) < I(B)` at `R = 3/2` and `I(B) < I(A)` at `R = 5/2`. Generality over admissible
indices is what makes it a theorem instead of an example. Requires the two things
`Econ/Reswitching.lean` currently punts: the neighbourhood form of the `Θ` ordering, and
Fratini's proposition 3 (net output per worker, eqs. 12–13). Aimed at named live claims
(Cachanosky–Lewin 2014/2016; Lewin–Cachanosky 2018a,b) — verify those
citations before citing. Venues: *Review of Political Economy*, *Metroeconomica*,
*Cambridge Journal of Economics*, Lean as appendix. Most of the work is stating the axioms
on the index defensibly, not proving them in Lean. Frame on the theorem, not the school.

### Paper 2 (target): the calculation problem as a communication lower bound

Formalize the finite core of Nisan–Segal: two agents, `L` indivisible items,
deterministic protocols as decision trees over finite message sets; prove that computing a
value-maximizing allocation forces a price for each of the `2^L − 1` bundles, hence
communication exponential in `L`. Chosen because it needs only `Fin`, `Finset.card` and
counting — no topology, no measure, no equilibrium existence — which is why it is
tractable where GE formalization is not. **Lower bounds are the unfilled niche; existence
results are what a prover hands you easily, which is why EconCSLib is full of them.** Read
Nisan–Segal in full before writing Lean against it.

### Do not

minimax; Nash; the praxeology audit as a paper (`arXiv:2606.18292` did the first-order
formalization; the honest yield of an audit is a taxonomy of carried-in premises, which is
an essay).

## Corrections, 2026-12-02 evening (from `deleg_7546c964`; each reproduced by me before acting)

1. **The sorry gate was dead.** `scripts/check.sh:19` ran `lake env lean Econ/*.lean`;
   `lean` accepts exactly one file, so it printed its usage banner and exited 1, and the
   banner contains no `sorryAx` — the grep could never fire on any input. Reproduced:
   `Expected exactly one file name`. Since `sorry` only *warns* and `lake build` passes with
   warnings, this was the one check meant to catch a fake proof. `:17` also printed errors
   without setting `fail`. Fixed with a per-file audit loop **plus a self-test that plants
   `drafts/Gap.lean` and fails the entire gate unless the kernel reports `sorryAx` for it.**
   A detector never shown to fire is not a detector.
2. **`Verified/Check.lean` was compiled by nothing.** `defaultTargets` listed `Livetest` and
   `Econ`; the gate scanned `Econ/` only; and the spike header claimed the gate scanned
   `Verified/` too. Fixed: `[[lean_lib]] Verified` with `roots = ["Check"]`, added to
   `defaultTargets` and to the gate's file list.
3. **"the bound the literature asserts for fifty years and never proves" was false, and I
   said it to Salt out loud.** Fratini's own sentence contains the proof: a nonzero
   quadratic has at most two roots, which is literally `quad_not_three_roots`. Retracted in
   the module docstring, the theorem docstring and the ledger. Most inflated sentence in a
   corpus whose whole claim is that prose never outruns the kernel.
4. **`switch_points_independent_of_wage` is `mul_lt_mul_of_pos_left`.** The model contains no
   wage variable, so it is a fact about the ordering on ℝ; the economic content lives in
   `unitCost`. Demoted to a remark in the ledger, kept in the file.
5. **Four Ricardo names asserted welfare the statements do not establish.** `mutualGain`,
   `england_strictGain`, `portugal_strictGain`, `ricardo_trade_beats_autarky` prove
   *unattainability*, and with no preferences in the file an unattainable bundle can also be
   worse. Renamed to `mutualUnattainability`, `england_bundle_unattainable`,
   `portugal_bundle_unattainable`, `ricardo_traded_bundles_unattainable`; the docstrings
   already said the true thing, which is exactly why the names were referee bait.
   `labourSaving` gained a scope note: marginal accounting identity, no feasibility
   constraint on `δ`, no welfare claim.
6. **My "the space is empty" claim was wrong and I delivered it to Salt as strategy.** I had
   found arXiv:2607.05987 and never searched for *libraries*. Same shape as the Sion miss
   one day apart: searched the vocabulary I expected, not the territory. New rule: before
   any "nobody has done this", search the artifact type (library, registry, repo), not just
   papers.

## Progress tracker


| Phase | Status |
|---|---|
| A1 register Econ lib | ☑ |
| A2 Ricardo theorems + 1817 table | ☑ |
| A3 scripts/check.sh | ☑ |
| A4 docs/ledger.md | ☑ |
| A5 negative controls (in-file) | ☑ |
| A6 Phase A audit | ☑ |
| B1 pin a published example + derive cost functions | ☑ (dated-labour, Fratini fn. 6) |
| B2 exact-arithmetic precheck + adversarial review | ☑ (its "sparsest" claim broken, both defects fixed) |
| B3 Lean exhibit: reswitching + exact switch set | ☑ 11 declarations, gate green |
| B4 switch count for this example | ☑ `switch_iff`; the general BBS bound stays ☐ |
| B5 negative control + ledger | ☑ simple-interest non-reswitching |
| B6 adversarial review of the *interpretation* | ☑ STANDS; six annotation defects fixed |
| C0 simplex representation spike (`drafts/SimplexSpike.lean`) | ☑ decided: our own `mixed n`; Sion accepts it, zero deprecation noise. `compact_mixed` left unfinished on purpose, see the file's VERDICT block |
| C game-theory dependency decision | ☑ decided: von Neumann on-pin via `Sion`; Nash (needs Brouwer) deferred |
| D praxeology audit | ☐ |
| E mechanism-design scope note | ☐ |

**Phase A verdict:** 11 public declarations, all reporting `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, `scripts/check.sh` → `ALL GATES PASS`, build clean with no warnings. Four commits on `master`.

**Phase B verdict:** `Econ/Reswitching.lean` now carries 14 public declarations (11 from the first pass, plus `switch_points_independent_of_wage` and `at_most_two_switch_points` with its helper `quad_not_three_roots` from the review round), same axiom set, zero `sorryAx`, whole-corpus gate green at 25 declarations across two files. The interpretation review returned INTERPRETATION STANDS with six prose defects, all fixed; the independent check confirmed the pair reswitches and broke my minimality claim twice. The dated-labour setting is deliberately minimal and the file header says what it does not reach: no produced means of production, hence no wage-profit frontier and no aggregate capital reversing. The exhibit is published, the switch points are exact integers, and the negative control shows the same coefficients cannot reswitch under simple interest. Two things still open: the interpretation review in flight, and whether the dated-labour setting is *too* easy — one commodity, no produced means of production. If the review calls that degenerate, the 3-good circulating pair in `scripts/precheck_b.py` becomes the next file, with Perron-Frobenius as the real formalization cost.

**Phase C verdict (decision, 2026-12-02):** von Neumann minimax becomes `Econ/Minimax.lean` on our existing pin by instantiating `Sion.exists_isSaddlePointOn` on `stdSimplex ℝ (Fin n)` with a bilinear payoff — no external dependency, no toolchain fork. Yao follows as a corollary. Nash stays blocked on Brouwer, which neither this pin nor anything we control supplies; the `v4.35.0` library that has it is parked at C5.

**Last updated:** 2026-12-02 20:15 — Phase B closed (14 declarations, review-clean, `75f4da2`). Sturm root counter fixed twice and now gated by 20 planted cases (`36660a3`). Phase C decision taken: `Mathlib/Topology/Sion.lean` is in our pin, so von Neumann minimax is standalone; the Lyu&Li `math-xmum/Brouwer` library is `v4.35.0`, one version behind, and is only needed for Nash — deferred with reasons. Next action: write the artifact paper (see the late-evening strategy decision below); C1 is **cancelled**, so do not open `Econ/Minimax.lean`.

## Strategy decision, 2026-12-02 late evening: Paper 1 cancelled, artifact first

A second independent review (`deleg_8d5346e4`) found two more holes in my verification
gate. I reproduced both before acting, and both were real.

1. The gate PASSED a corpus file containing `exact (sorry : 1 = 1)`. The kernel's own
   `warning: declaration uses \`sorry\`` was sitting unread in the gate's output because
   the gate grepped only `sorryAx`, which appears only for declarations that happen to
   carry a hand-written `#print axioms` line.
2. It PASSED an indented `axiom badAxiom : False` inside a namespace plus a theorem proved
   from it: the source scan anchored `^axiom ` at column 0, and the using theorem had no
   audit line, so the axiom-set check never saw it.

Fixed in `9495e92`: one `audit_file()` applies rules R0-R5 to every file, six planted
failure shapes run through that same function on every gate run, and a **clean file must be
accepted** (counter-control against an always-red gate). The axiom rule became "the set must
equal the allowed three exactly", which is what catches a foreign axiom entering through a
proof. CI now runs the gate, since `lean-action` alone is green on a `sorry`.

Two meta-lessons, both already costing me a commit:
- A detector tested only on the shape it was written for is not a gate. Two generations of
  that failure, both found by someone else.
- A broken detector must not be allowed to speak. My first R4 had an invalid ERE bracket
  (`[({[:]`), grep exited 2, and `|| true` turned the *tool error* into an empty string that
  then printed as a MISMATCH on my own clean files. v1 of this gate read a tool error as
  silence; that read it as a finding. Both directions are now loud.

### Paper 1 is dead, and why

- **My logic was inverted.** I wrote that the contribution must be bought by "strengthening
  the axioms until the result stops being trivial". For `∀ I ∈ A, ¬P(I)`, adding hypotheses
  shrinks `A` and makes the claim *weaker*. Non-triviality here would need a characterization
  ("the consistent indices are exactly...") or a quantitative conclusion, not more hypotheses.
- **The type encodes the answer.** With `index : Technique → ℝ`, the index cannot see `R`, so
  of course it cannot rank correctly at every interest factor. The quantifier over indices
  adds nothing the signature has not already decided.
- **Prior art in prose.** Asaf, *Mathematical Theory of Capital*, SSRN 7559682 — 385 pp.,
  date written 18 Jun 2026, posted 5 Oct 2026, 0 references, 36 downloads, not refereed
  (verified on the SSRN abstract page). Search snippet carries the exact shape: an index of
  "capital intensity" assigned to the techniques would have to rank A below B and above B.
  Not peer-reviewed, but dated before this project.
- **Cheap prerequisite = thin paper.** The one thing Paper 1 needed (neighbourhood form of
  the `Θ` ordering) is strict inequality at `R = 2` plus continuity of a rational function
  with positive denominator. A few lines. That made Paper 1 closer only by making it smaller.

### What IS verified new, and is therefore the deliverable

**No machine-checked reswitching exists.** Evidence, all collected 2026-12-02:
- Grepped our pinned mathlib (`.lake/packages/mathlib/Mathlib`, 9k+ files) for
  `reswitch|resumption|capital.?intensity|average period of production|cambridge capital`:
  **zero hits**. Also no Leontief/Sraffa input-output adjacency.
- EconCSLib's own completed list (`arXiv:2606.16144` §2.2) contains no capital theory.
- Web search for a proof-assistant formalization of reswitching: none (the hits were input-
  output literature, e.g. ten Raa, *Reswitching and capital models*, J. Econ. Struct. 2022).

So the artifact is the contribution: *a machine-checked reswitching exhibit, with an axiom
ledger, two negative controls, a certified root counter, and a gate that self-tests*. Target
Journal of Formalized Reasoning, or the ITP/CPP experience track, or a Lean workshop. One to
two weeks; the cost is writing, not proving. It also makes this corpus citable prior art
before either bigger bet is attempted. I dismissed this earlier as "a checkmark on a 2018
note"; that was wrong, because the checkmark is the thing nobody else has.

### Order of work from here

1. Artifact paper on the existing corpus. Ship it.
2. The `Θ`-continuity lemma (`duration` is continuous in `R` where the denominator is
   positive, so the strict ordering at a switch point holds on a neighbourhood). Cheap, real,
   and the only genuine strengthening available in the current file.
3. BBS 1966 p. 542 as the honest generalization of `at_most_two_switch_points`: *at most `n`
   switch points between two techniques in an `n`-sector model, and `n` is tight*.
   Unformalized anywhere. Cost is Perron-Frobenius, which per the reviewer is NOT in our pin
   (`Mathlib/LinearAlgebra/Matrix/Irreducible/Defs.lean` has irreducibility as quiver
   reachability only). Budget 2-4 weeks; kill it if PF alone exceeds three days.
4. Nisan–Segal statement probe, one week, `drafts/` only. Gate: can I state "the protocol
   reveals a price for bundle S" without inventing a definition the paper does not give? If
   not, the artifact paper is the deliverable and the lower bound stays a citation.

Framing note for the capital thread: the average period of production is not a dead
heterodox relic. Antràs, *Measuring the Average Period of Production* (NBER w33499) uses it
in the mainstream. Any sentence claiming the concept is settled-dead has to be squared with
that, and I have not read w33499.

**Session resume pointer:** read `docs/ledger.md`, the tracker above, then run `scripts/check.sh`. Project root `~/.local/share/lean-math/mathlib-lab`; every command needs `export PATH="$HOME/.elan/bin:$PATH"`.
