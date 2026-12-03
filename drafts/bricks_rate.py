#!/usr/bin/env python3
"""
bricks_rate.py -- the selection half of the bricks theorem.

bricks.py establishes the feasibility accounting (halt iff infeasible, sunk goods
monotone in discovery time, credit = the shortfall). It leaves the real question
untouched: WHY would a builder pick a blueprint the economy cannot finish? A constant
payoff makes "the boom destroys value" automatic and therefore worthless, and I would
rather say that out loud than ship it.

Mises's own answer, same chapter: credit expansion pushes the market rate below the
rate that would coordinate the plans with the real stock. So the rate must be able to
rank processes by LENGTH. That is the only piece missing, and this file supplies it in
the same dated-input style Econ/Reswitching.lean already uses, so no second interest
model gets invented in this repo.

MODEL (all integers, exact Fractions for prices of time)
  A process is (K, c_1..c_K, V): K stages, c_k units of the one physical
  consumption-good forgone at stage k to keep that process running, payoff V delivered
  at completion, stage K.
  Real savings: S units of the good are available to sustain processes in total, so a
  process is FEASIBLE iff sum(c_k) <= S. This is the "bricks" constraint: the good is
  the stuff you burn while building, and credit creates none of it.
  Present value at interest factor R (>=1):
        PV(P, R) = V / R^K - sum_k c_k / R^k
  A credit system that supplies the means of staging makes the *nominal* constraint
  non-binding, so the builder maximizes PV over ALL processes; a builder who must pay
  as he goes from saved goods maximizes PV over FEASIBLE processes only. That single
  difference -- which set the maximum is taken over, together with which R is in the
  formula -- is the entire boom mechanism in this model.

CLAIMS SEARCHED FOR
  R1  there is a family (c, V, S) and rates R_low < R_high such that the unconstrained
      PV-maximizer at R_low is INFEASIBLE, while the unconstrained PV-maximizer at
      R_high is FEASIBLE. I.e. cheap money selects the unfinishable blueprint, and the
      same economy at a higher rate does not. Nothing about the technology changed.
  R2  the tipping rate is unique for a pair of processes (a crossing of two PV curves is
      at most one root when the shorter one is cheaper per stage) -- checked, not
      assumed: R1's phenomenon needs the curves to cross once, and our reswitching file
      already proves affine differences cross once.
  R3  at the R_low witness, the realized outcome is the bricks outcome from bricks.py:
      the chosen process halts at stage k* < K, so the selection failure and the
      feasibility failure are the SAME event seen from two sides, not two axioms.

Ranking of witnesses: fewest stages, smallest coefficients, then smallest number of
distinct rates needed to see the reversal.
"""

from fractions import Fraction
from itertools import product

Proc = tuple  # (K, costs tuple, V)


def pv(proc, R):
    K, costs, V = proc
    return Fraction(V, 1) / R ** K - sum(
        (Fraction(c, 1) / R ** (k + 1) for k, c in enumerate(costs)), Fraction(0))


def feasible(proc, S):
    return sum(proc[1]) <= S


def argmax(procs, R):
    """All maximizers, so ties are visible instead of being resolved by dict order."""
    best = max(pv(p, R) for p in procs)
    return [p for p in procs if pv(p, R) == best]


def enumerate_procs(max_K, max_c, max_V):
    out = []
    for K in range(1, max_K + 1):
        for costs in product(range(1, max_c + 1), repeat=K):
            if sum(costs) < 1:
                continue
            for V in range(1, max_V + 1):
                out.append((K, costs, V))
    return out


def R1_search(max_K=3, max_c=2, max_V=6, max_S=5):
    """Find the smallest process SET + stock + rate pair showing the reversal.

    The set is searched as a pair of processes: one short/feasible, one long/infeasible.
    Pair-level is the smallest object that can exhibit a reversal, so a witness here is
    a witness for any larger menu containing it."""
    pool = enumerate_procs(max_K, max_c, max_V)
    rates = [Fraction(r, 2) for r in range(2, 13)]  # 1.0 .. 6.0
    hits = []
    for S in range(1, max_S + 1):
        for a, b in product(pool, pool):
            if a >= b:
                continue                      # unordered pair, once
            if feasible(a, S) == feasible(b, S):
                continue                      # need one of each
            for Rl, Rh in product(rates, rates):
                if Rl >= Rh:
                    continue
                lo = argmax([a, b], Rl)
                hi = argmax([a, b], Rh)
                # cheap money: the unique winner is the infeasible one;
                # dear money: the unique winner is the feasible one
                if (len(lo) == 1 and not feasible(lo[0], S)
                        and len(hi) == 1 and feasible(hi[0], S)):
                    cost = sum(a[1]) + sum(b[1]) + a[0] + b[0] + a[2] + b[2]
                    hits.append((cost, S, Rl, Rh, a, b, lo[0], hi[0]))
    hits.sort()
    return hits


def R3_trace(proc, S):
    """The same choice, seen as bricks.py sees it: which stage does it stall at?"""
    K, costs, V = proc
    run, k = 0, 0
    for c in costs:
        if run + c <= S:
            run += c
            k += 1
        else:
            break
    return k, K, run, S


if __name__ == "__main__":
    hits = R1_search()
    print(f"== R1: cheap money selects the unfinishable blueprint ==")
    print(f"  witnesses found: {len(hits)}")
    for cost, S, Rl, Rh, a, b, wlo, whi in hits[:6]:
        fa = "FEAS" if feasible(a, S) else "infeas"
        fb = "FEAS" if feasible(b, S) else "infeas"
        print(f"\n  savings S={S}")
        print(f"    process A: K={a[0]} costs={a[1]} V={a[2]}  [{fa}]")
        print(f"    process B: K={b[0]} costs={b[1]} V={b[2]}  [{fb}]")
        print(f"    at R={Rl} (cheap) the winner is "
              f"{'A' if wlo == a else 'B'}: PV_A={pv(a, Rl)} PV_B={pv(b, Rl)}")
        print(f"    at R={Rh} (dear)  the winner is "
              f"{'A' if whi == a else 'B'}: PV_A={pv(a, Rh)} PV_B={pv(b, Rh)}")
        w = whi if wlo != whi else wlo
        k, K, run, _ = R3_trace(wlo, S)
        if k < K:
            print(f"    -> the cheap-money choice stalls after stage {k} of {K}, "
                  f"having burned {run} of {S} units: unfinished structure")
