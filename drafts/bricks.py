#!/usr/bin/env python3
"""
The bricks model: Mises's master-builder passage (Human Action ch. XX sec. 6, quoted
verbatim in docs/citations.md) rendered as exact finite arithmetic, before any Lean is
written. Source statement being formalized:

  "The whole entrepreneurial class is, as it were, in the position of a master-builder
   whose task it is to erect a building out of a limited supply of building materials.
   If this man overestimates the quantity of the available supply, he drafts a plan for
   the execution of which the means at his disposal are not sufficient. He oversizes the
   groundwork and the foundations and only discovers later in the progress of the
   construction that he lacks the material needed for the completion of the structure.
   It is obvious that our master-builder's fault was not overinvestment, but an
   inappropriate employment of the means at his disposal."

Deliberate scope choices, stated so a referee can attack them rather than the arithmetic.

  * ONE GOOD PER COMMODITY, integer quantities, no prices anywhere in the core. This is
    the feasibility skeleton Mises's sentence actually asserts; it needs no
    Perron-Frobenius layer and no equilibrium concept.
  * Credit enters ONLY as a belief error. A credit injection does not move a single
    brick: it changes the vector the builder plans against, S -> S + eps with eps >= 0
    and eps != 0. That is exactly the difference between "does not start" and "starts".
  * Goods are consumed on use (irreversible), and a halted structure has salvage value
    sigma * (share built) * v with sigma in [0,1]. sigma = 0 is fully specific capital.
  * The interest rate is NOT in the core. It is a time-preference discount on the
    completion payoff and it lives in a separate function, because our reswitching file
    already owns dated-input compounding and this file must not invent a second one.

Claims probed here, each of which becomes one Lean declaration:
  C1 halt_stage      : a plan is completable iff its cumulative requirement is <= S
                       componentwise; otherwise construction stops at a stage k* < K.
  C2 credit_is_the_gap: the smallest eps that makes an infeasible plan startable is the
                       per-good shortfall max_g (B_K)_g - S_g. (eps is exactly the
                       overestimate; there is no other channel.)
  C3 later_is_worse  : the goods sunk and the value lost are both non-decreasing in the
                       discovery stage k*, and strictly increasing when the residual
                       stock still supported a positive-value feasible plan.
  C4 the boom destroys: the best feasible plan under the TRUE S has value >= starting the
                       big plan and halting; strict whenever a feasible plan remains at
                       the halt stage.
"""

from itertools import product

# ---------------------------------------------------------------- the model

Plan = tuple  # stage requirements, each a tuple over goods: ((g0,g1,...), (...), ...)


def cumulative(plan):
    out, run = [], [0] * len(plan[0])
    for stage in plan:
        run = [r + s for r, s in zip(run, stage)]
        out.append(tuple(run))
    return out


def feasible(plan, S):
    return all(all(b <= s for b, s in zip(B, S)) for B in cumulative(plan))


def halt_stage(plan, S):
    """Last stage whose cumulative requirement still fits the real stock.

    Construction can complete stage k iff cumulative(k) <= S. It halts at the first
    stage that does not fit, so the number of stages actually built is the number of
    leading stages that fit."""
    cum = cumulative(plan)
    k = 0
    for B in cum:
        if all(b <= s for b, s in zip(B, S)):
            k += 1
        else:
            break
    return k  # 0 <= k <= K ; k < K means the structure is unfinished


def shortfall(plan, S):
    """min eps (a single scalar added to every good's apparent availability) that makes
    the whole plan look feasible."""
    return max(max(b - s for b, s in zip(B, S)) for B in cumulative(plan))


def value_built(plan, S, v, sigma):
    """Payoff of starting `plan` against the true stock S: complete -> v; halted ->
    salvage of the fraction of the built structure, in [0, v]."""
    K = len(plan)
    k = halt_stage(plan, S)
    if k == K:
        return v
    if sigma == 0:
        return 0
    built = sum(sum(stage) for stage in plan[:k])
    total = sum(sum(stage) for stage in plan)
    return (sigma * v * built) // total if all(isinstance(x, int) for x in (sigma, v)) \
        else sigma * v * built / total


# ---------------------------------------------------------------- the searches

def enumerate_plans(n_goods, max_stages, max_coef):
    """All plans with stages of size >= 1 (a stage that consumes nothing is not a
    stage), bounded so the search is exhaustive rather than sampled."""
    stage_space = [s for s in product(range(max_coef + 1), repeat=n_goods)
                   if sum(s) >= 1 and max(s) <= max_coef]
    for K in range(1, max_stages + 1):
        for stages in product(stage_space, repeat=K):
            yield stages


def best_feasible_value(n_goods, max_stages, max_coef, S, v):
    """max value over plans completable with the real stock; 0 = build nothing."""
    best = 0
    for p in enumerate_plans(n_goods, max_stages, max_coef):
        if feasible(p, S):
            best = max(best, v)
    return best


def C1_exhaustive(n_goods=2, max_stages=3, max_coef=2, max_S=4):
    """C1: halt_stage(plan) == K  <=>  plan feasible. Exhaustive over small instances."""
    bad = []
    count = 0
    for S in product(range(1, max_S + 1), repeat=n_goods):
        for p in enumerate_plans(n_goods, max_stages, max_coef):
            count += 1
            if (halt_stage(p, S) == len(p)) != feasible(p, S):
                bad.append((p, S))
    return count, bad


def C2_min_eps(n_goods=2, max_stages=3, max_coef=2, max_S=4):
    """C2: shortfall(plan,S) is the least eps making the plan feasible against S+eps."""
    bad = []
    count = 0
    for S in product(range(1, max_S + 1), repeat=n_goods):
        for p in enumerate_plans(n_goods, max_stages, max_coef):
            count += 1
            e = shortfall(p, S)
            Sp = tuple(s + e for s in S)
            if not feasible(p, Sp):
                bad.append(("not_enough", p, S, e))
                continue
            if e > 0:
                Sm = tuple(s + e - 1 for s in S)
                if feasible(p, Sm):
                    bad.append(("not_minimal", p, S, e))
    return count, bad


def find_minimal_boom(n_goods=2, max_stages=4, max_coef=3, max_S=4, v=100, sigma=0):
    """Smallest instance where a credit delusion starts a plan that (a) cannot be
    finished, (b) destroys value against doing nothing, and (c) halts strictly before
    completion. Ranked by total physical content."""
    hits = []
    for S in product(range(1, max_S + 1), repeat=n_goods):
        # value of the best plan that IS completable with the real stock -- one pass per
        # stock, not one pass per (plan, stock) pair.
        all_plans = list(enumerate_plans(n_goods, max_stages, max_coef))
        best_alt = max([v for q in all_plans if feasible(q, S)] or [0])
        for p in all_plans:
            if feasible(p, S):
                continue                      # must be infeasible in reality
            e = shortfall(p, S)
            if not feasible(p, tuple(s + e for s in S)):
                continue                      # eps must be able to justify it
            k = halt_stage(p, S)
            if k == 0:
                continue                      # nothing sunk: no boom, just a false start
            vb = value_built(p, S, v, sigma)
            if vb < best_alt:
                weight = sum(sum(st) for st in p)
                hits.append((weight, len(p), k, p, S, e, vb, best_alt))
    hits.sort()
    return hits[:5]


def C3_monotone_discovery():
    """C3: force the halt to be discovered at stage d (early warning) vs at the real
    stage k*. Sunk goods are non-decreasing in d; so is the value at risk."""
    S = (4, 3)
    plan = ((1, 1), (1, 1), (1, 1), (1, 1))     # needs 4,4 -> good 1 is the bottleneck
    k = halt_stage(plan, S)
    cum = cumulative(plan)
    rows = []
    for d in range(0, k + 1):
        sunk = sum(sum(st) for st in plan[:d])
        rows.append((d, cum[d - 1] if d else (0, 0), sunk))
    return k, S, rows


if __name__ == "__main__":
    print("== C1: halt iff feasible ==")
    n, bad = C1_exhaustive()
    print(f"  instances checked: {n}   counterexamples: {len(bad)}")

    print("== C2: the credit injection is exactly the shortfall ==")
    n, bad = C2_min_eps()
    print(f"  instances checked: {n}   counterexamples: {len(bad)}")

    print("== C3: earlier discovery sinks fewer goods ==")
    k, S, rows = C3_monotone_discovery()
    print(f"  plan ((1,1)x4) needs (4,4); real stock {S}; halts after k*={k} stages")
    for d, cum, sunk in rows:
        print(f"    halt discovered at stage {d}: cumulative {cum}, goods sunk {sunk}")
    sunk_only = [r[2] for r in rows]
    print(f"  sunk sequence {sunk_only} non-decreasing: "
          f"{all(x <= y for x, y in zip(sunk_only, sunk_only[1:]))}")

    print("== C4: smallest value-destroying booms (sigma=0, specific capital) ==")
    for w, K, k, p, S, e, vb, alt in find_minimal_boom():
        print(f"  goods={w} stages={K} halt k*={k}  plan={p}  stock={S}  "
              f"min credit to delude={e}  outcome={vb} vs feasible alternative={alt}")
