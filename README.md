# Verified economics: machine-checked results in Lean 4

Forty-three theorems about how trade, prices and money work, each one checked by
a proof assistant rather than by a human reading a proof. The interesting part is
not that a computer helped. It is that the claims below are no longer opinions
about what a model says — they are theorems, and you can verify every one of them
on your own laptop ([instructions further down](#check-it-yourself-rather-than-trusting-us)).

A proof assistant does not understand economics and cannot be argued with. It
checks a proof against the rules of logic, line by line. If it accepts a theorem,
the theorem follows from its stated assumptions with no gaps, no "it can be
shown", and no appeal to intuition. Everything here rests on three standard
logical building blocks and nothing else: no hidden assumption, no placeholder
steps.

## The results, in plain language

### 1. Being better at everything still leaves you needing to trade

Suppose one producer is absolutely better than another at making both goods. The
naive conclusion is that the worse producer has nothing to offer. The theorem says
otherwise, and says exactly when: what matters is not who is cheaper but who is
*relatively* cheaper. Trade can make both better off even when one of them beats
the other at everything, and the boundary between "can" and "cannot" is arithmetic
you can compute.

This is David Ricardo's comparative advantage from 1817, usually presented with a
story about cloth and wine plus a hand-wave about "opportunity cost". Here the
reasoning is exact and the conditions are written down rather than implied.

*Formalized in `Econ/Ricardo.lean` (11 results).*

### 2. The interest rate is not a dial that reads off how scarce capital is

This one was an actual fight between Cambridge, England and Cambridge,
Massachusetts in the 1960s, and it was settled with word games and authority
rather than proof. The claim under attack is something economists say out loud:
capital is scarcer when the interest rate is high, and a lower interest rate
makes producers switch to more capital-intensive methods.

The theorem here proves the failure mode, called **reswitching**. A production
technique can be the cheapest choice at a low interest rate, get beaten by
another technique in the middle range, and then become the cheapest choice *again*
at a high rate. So the neat story — one number measuring one physical scarcity,
steering technique choice smoothly — cannot be right in general. Not "has
exceptions". Impossible as a general statement, and here is a case you can
compute.

What makes this worth a machine: the original debate was poisoned by treating "the
amount of capital" as a single measurable quantity, which is exactly the
assumption that begs the question. Nothing in this file is permitted to use an
aggregate capital quantity at all.

*Formalized in `Econ/Reswitching.lean` (14 results).*

### 3. Any procedure that gets allocation right is already speaking in prices

The main result. A 2006 theorem of Noam Nisan and Ian Segal that had never been
formally proved anywhere before — not in Lean, not in Coq, not in Isabelle.

Setting: a group of people with private information about what they value. A
*procedure* is any scheme for reaching a decision: somebody proposes something,
everybody checks whether they would accept it, and if everyone accepts, the
proposal stands. Nothing about the procedure is assumed to be efficient,
incentive-compatible, market-like, or well designed. Nobody has been told to talk
in prices. There is no market and no auctioneer in the model.

The theorem: such a procedure reliably reaches efficient outcomes **if and only
if** its messages can be read as carrying prices.

One direction is the classical fact that competitive prices deliver efficient
outcomes. The other direction is the strange one, and it is the result. If your
procedure works, then it is *already* a price system, whether or not anyone
intended it. You do not get to design a clever non-price mechanism that achieves
efficient allocation. The prices are neither assumed nor chosen: they can be
**extracted mechanically from the messages**, as "the most any agent could have
been paid to accept this message instead of what he announced". A procedure that
reliably allocates well cannot help but be quoting prices.

The easy half is that prices imply efficiency (the First Welfare Theorem, a few
lines). The hard step is the one economists skip in prose: showing that each
agent's individual worst case can be assembled into one coherent scenario, which
requires that what a message means depends only on each agent's own information
and not on what the others happen to hold. The proof names exactly which
assumption does that work — something the original paper never says out loud.

We also proved the class of such procedures is not empty: a concrete
"declare-everything" mechanism satisfies the hypothesis. So this is a
characterization of something, not a statement about nothing.

*Formalized in `Econ/Prices.lean` (12 results).*

### 4. Barter contains no money, and that is a theorem rather than a mood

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

*Formalized in `Econ/Medium.lean` (6 results). The hard part of their model — that
an equilibrium exists, that in one parameter region none does, and that in another
region which equilibrium you land in is decided by what people believe the others
will do — is not proved yet.*

## What is *not* proved, said plainly

- **Money's emergence is not proved yet.** Only the rules of the Kiyotaki–Wright
  game and the shape of their strategy space are checked. Existence, uniqueness
  and belief-driven multiplicity are still to come.
- Two formulas in the Kiyotaki–Wright paper were unreadable in the copy we could
  access. Wherever a result eventually depends on them they will appear in the
  code as **named assumptions, visible in the theorem statement**, never as facts.
  If we cannot read it, we do not get to believe it silently.
- **The cost of prices in bits is not proved yet.** The follow-up to result 3 asks
  how much information those price-carrying messages must contain; the expected
  bound is logarithmic in the number of possible situations. It needs a
  generalization first, because the paper's version compares agents with
  *different* kinds of private information.
- A companion Nisan–Segal result, a `(2^L − 1)` bound, is about geometric
  dimension rather than bits. We **cite** it; we do not claim to have proved it.
- **Nothing here says markets beat planning, or that any real institution behaves
  like these models.** Every model in this repository presupposes a known set of
  feasible allocations, a common standard of value with free side-transfers, and
  common knowledge of what is possible. The results concern what any decision
  procedure must *communicate*, given those assumptions. Each source file says so
  at the top.

## Check it yourself rather than trusting us

Nothing requires trusting this README, or us, or even the gate script. The proof
assistant is the authority.

```bash
lake build          # builds everything; fails if any proof is broken
./scripts/check.sh  # the audits
```

Toolchain and libraries are pinned in `lean-toolchain` and
`lake-manifest.json`, so what you build is what we built.

`lake build` type-checks every theorem. `./scripts/check.sh` adds five audits per
file: no placeholder proofs (`sorry`) in any spelling; no result depending on a
placeholder; no axiom outside the three allowed ones; every stated theorem
actually audited; no new axioms declared anywhere.

The gate also tests *itself*. Every run plants six fake failures — a placeholder
proof here, a smuggled-in axiom there, a theorem with no audit line there — and
goes red if any fake failure slips through. It also plants one genuinely clean
file and goes red if *that* gets rejected, because a detector that fails
everything is as useless as one that passes everything. Twice now this
self-testing caught a bug in the gate rather than in the mathematics, including
the day it flagged our own best-behaved results for using *too few* axioms. Both
fixes are in the history, with the reasoning.

`docs/ledger.md` lists every theorem, what it assumes, and which logical building
blocks it uses. `docs/citations.md` is the provenance ledger: every claim about
someone else's paper, with who checked it and how.

## Our mistakes, left in on purpose

The citation ledger keeps its corrections visible instead of editing them out.
Three citations this project initially asserted were wrong or invented outright: a
fabricated paper title, a claim that another repository contained a file that does
not exist, and a reference to a chapter by an economist whose name appears zero
times in the source it was cited from. Each is a permanent correction row with the
evidence that killed it. A verification project whose error log is invisible is not
verifying anything.

## Layout

| Path | What's in it |
|---|---|
| `Econ/Ricardo.lean` | comparative advantage |
| `Econ/Reswitching.lean` | reswitching; no aggregate capital quantity permitted |
| `Econ/Prices.lean` | Nisan–Segal Proposition 1: the message ↔ price characterization |
| `Econ/Medium.lean` | Kiyotaki–Wright 1989, part 1: strategy space and what a medium is |
| `Verified/Check.lean` | three throwaway true propositions whose job is to prove the audit works |
| `docs/ledger.md` | per-theorem ledger of assumptions and axioms |
| `docs/citations.md` | provenance ledger, corrections and retractions kept |
| `scripts/check.sh` | the self-testing gate |
| `.hermes/plans/` | the research plan, including results we decided *not* to chase |
| `drafts/` | **unfinished and unendorsed.** Includes quarantined claims we believe to be false, labelled as such in the files. Not in the build, not in the claims above |

License: Apache 2.0, see `LICENSE`. The full commit history is public, including
the corrections, so the provenance claims above can be checked rather than read.
