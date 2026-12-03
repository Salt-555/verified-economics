#!/usr/bin/env python3
"""Regression test for the Sturm root counter in precheck_b.py.

Why this file exists: the precheck self-flagged 'COUNTS DISAGREE' on a candidate
whose only root in the search interval sat exactly on the upper bound, and two
planted cases (root at the lower endpoint; roots at both endpoints) revealed that
the endpoint handling was wrong in the opposite direction from the one first
fixed. A root counter that has not been tested against roots placed on purpose is
not a root counter.

Run: python3 scripts/test_sturm.py   (exit 0 = all cases pass)
"""
import importlib.util
import os
import sys
from fractions import Fraction as F

_here = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("precheck_b",
                                               os.path.join(_here, "precheck_b.py"))
assert _spec is not None and _spec.loader is not None
mod = importlib.util.module_from_spec(_spec)
sys.modules["precheck_b"] = mod
_spec.loader.exec_module(mod)
Poly = mod.Poly


def linear(r):
    return Poly([-F(r), F(1)])


def roots(rs):
    p = Poly([1])
    for r in rs:
        p = p * linear(r)
    return p


# (name, polynomial, lo, hi, expected # DISTINCT roots in the OPEN interval)
CASES = [
    ("two simple interior", roots([F(3, 2), F(5, 2)]), F(1), F(3), 2),
    ("one interior, one outside", roots([F(3, 2), F(7)]), F(1), F(3), 1),
    ("none, both outside", roots([F(-1), F(7)]), F(1), F(3), 0),
    ("double root interior", roots([F(3, 2), F(3, 2)]), F(1), F(3), 1),
    ("root exactly at lo endpoint", roots([F(1), F(5, 2)]), F(1), F(3), 1),
    ("root exactly at hi endpoint", roots([F(3, 2), F(3)]), F(1), F(3), 1),
    ("roots at BOTH endpoints only", roots([F(1), F(3)]), F(1), F(3), 0),
    ("quartic, four interior", roots([F(6, 5), F(7, 5), F(8, 5), F(9, 5)]), F(1), F(2), 4),
    ("quartic, two double interior",
     roots([F(6, 5), F(6, 5), F(8, 5), F(8, 5)]), F(1), F(2), 2),
    ("no real roots", Poly([F(1), F(0), F(1)]), F(1), F(3), 0),
    ("linear", roots([F(2)]), F(1), F(3), 1),
    ("constant nonzero", Poly([F(5)]), F(1), F(3), 0),
    ("triple root", roots([F(2), F(2), F(2)]), F(1), F(3), 1),
    ("root at hi plus one interior", roots([F(4, 3), F(2)]), F(1), F(2), 1),
    # the case the search actually produces: a MULTIPLE root on the endpoint.
    # Counting these without first taking the square-free part inflates the
    # result, which is how a candidate with no interior root at all got accepted.
    ("simple root at hi (control for the cases below)",
     roots([F(3, 2), F(3)]), F(1), F(3), 1),
    ("double root exactly at hi, interior root",
     roots([F(3, 2), F(3), F(3)]), F(1), F(3), 1),
    ("double root exactly at lo endpoint",
     roots([F(1), F(1), F(5, 2)]), F(1), F(3), 1),
    ("triple root exactly at hi endpoint",
     roots([F(3), F(3), F(3), F(3, 2)]), F(1), F(3), 1),
    ("double at hi + double at lo, nothing inside",
     roots([F(1), F(1), F(3), F(3)]), F(1), F(3), 0),
    # the real candidate that tripped the flag, scaled to this interval's shape:
    # roots 2 (double), 5/2, 10, searched on (1, 2): nothing inside.
    ("real flagged candidate, double root at bound",
     Poly([F(3), F(-9, 2), F(237, 100), F(-99, 200), F(3, 100)]), F(1), F(2), 0),
]


def main():
    fails = []
    for name, p, lo, hi, want in CASES:
        got = p.roots_in(lo, hi)
        ok = got == want
        print(f"{'ok  ' if ok else 'FAIL'} {name:36s} deg {len(p.c)-1} "
              f"({lo},{hi}): want {want} got {got}")
        if not ok:
            fails.append(name)
    print()
    if fails:
        print(f"STURM COUNTER BROKEN: {len(fails)}/{len(CASES)} failures -> {fails}")
        return 1
    print(f"STURM COUNTER OK: {len(CASES)}/{len(CASES)} planted cases pass")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
