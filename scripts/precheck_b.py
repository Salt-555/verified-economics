#!/usr/bin/env python3
"""
Phase B2 precheck: hunt for the simplest Sraffian technique pair that reswitches.

Model (circulating capital, uniform profit rate, wage good = commodity 0):
    p = (1+r) A p + w l      with w := 1,  phi := 1+r
    p(phi) = (I - phi A)^{-1} l = adj(I - phi A) l / det(I - phi A)

Technique comparison at each r: the technique with the lower price of corn
(commodity 0) is the cost-minimising one. A SWITCH is a root of

    D(phi) = num0_alpha(phi) * den_beta(phi) - num0_beta(phi) * den_alpha(phi)

inside the common admissible interval phi in (1, min(1/rho(A_alpha), 1/rho(A_beta))),
where rho is the Perron root, equivalently r in (0, min(R_alpha, R_beta)).

RESWITCHING = at least two switches AND the technique that is cheapest just
above r = 0 is also cheapest near the top of the range (an A -> B -> A pattern).

Everything is exact rational arithmetic (fractions.Fraction) with a Sturm
sequence for exact root counts and Descartes' rule of signs as an independent
upper-bound cross-check. A separate floating-point pass recomputes the price
curves with numpy linear algebra, so the claimed switch count comes from two
independent computations.

Deterministic: fixed seed. Run: python3 scripts/precheck_b.py
"""

from fractions import Fraction
import random

# ---------------------------------------------------------------- polynomials


class Poly:
    """Polynomial over Fraction, ascending coefficient list, no trailing zeros."""

    def __init__(self, coeffs):
        c = [Fraction(x) for x in coeffs]
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        self.c = c

    @staticmethod
    def const(x):
        return Poly([x])

    def is_zero(self):
        return len(self.c) == 1 and self.c[0] == 0

    def __add__(self, o):
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0)
                     + (o.c[i] if i < len(o.c) else 0) for i in range(n)])

    def __sub__(self, o):
        n = max(len(self.c), len(o.c))
        return Poly([(self.c[i] if i < len(self.c) else 0)
                     - (o.c[i] if i < len(o.c) else 0) for i in range(n)])

    def __neg__(self):
        return Poly([-x for x in self.c])

    def __mul__(self, o):
        out = [Fraction(0)] * (len(self.c) + len(o.c) - 1)
        for i, a in enumerate(self.c):
            if a:
                for j, b in enumerate(o.c):
                    out[i + j] += a * b
        return Poly(out)

    def eval(self, x):
        # exact Horner evaluation of this polynomial at a Fraction;
        # this is a method named eval, not Python's builtin eval().
        x = Fraction(x)
        acc = Fraction(0)
        for a in reversed(self.c):
            acc = acc * x + a
        return acc

    def derivative(self):
        if len(self.c) == 1:
            return Poly([0])
        return Poly([i * self.c[i] for i in range(1, len(self.c))])

    def sign_variations(self):
        """Descartes: upper bound on positive real roots (counted with multiplicity)."""
        nz = [a for a in self.c if a != 0]
        v, s = 0, None
        for a in nz:
            s2 = 1 if a > 0 else -1
            if s is not None and s2 != s:
                v += 1
            s = s2
        return v

    def sturm(self):
        """Sturm chain, exact, via pseudo-division on Fractions."""
        chain = [self, self.derivative()]
        while True:
            a, b = chain[-2], chain[-1]
            if b.is_zero():
                break
            r = poly_mod(a, b)
            chain.append(-r)
        return [p for p in chain if not p.is_zero()] or [self]

    def squarefree(self):
        """p / gcd(p, p'): same DISTINCT roots as p, every one simple.

        Root counting has to happen on this, not on p. The theorem needs interval
        endpoints that are not roots at all, and my endpoint correction below is
        only valid for simple roots. Multiple roots sitting exactly on an endpoint
        are the normal case in this search, not a corner: the upper endpoint is the
        Perron bound 1/rho(A), and a technique's price function reaches it with a
        double root whenever a self-substituting sector saturates there.
        """
        g = poly_gcd(self, self.derivative())
        if g.is_zero() or (len(g.c) == 1 and g.c[0] == 1):
            return self
        return poly_divmod(self, g)[0]

    def roots_in(self, lo, hi):
        """Exact count of distinct real roots in the OPEN interval (lo, hi),
        lo/hi Fractions. The Sturm V-drop gives (lo, hi] semantics, so roots
        sitting exactly on an endpoint are removed afterwards; without that
        removal a root at hi is counted, which silently accepted bogus
        'reswitching' driven by a root pinned at the Perron bound. Counting runs on
        the square-free part so that every root is simple, which is what makes the
        single endpoint correction legal: see squarefree()."""
        q = self.squarefree()
        if len(q.c) == 1:
            return 0
        chain = q.sturm()
        if len(chain) < 2:
            return 0

        def v_at(x):
            v, s = 0, None
            for p in chain:
                y = p.eval(x)
                if y == 0:
                    continue
                s2 = 1 if y > 0 else -1
                if s is not None and s2 != s:
                    v += 1
                s = s2
            return v

        n = v_at(Fraction(lo)) - v_at(Fraction(hi))
        # The V-drop has (lo, hi] semantics: a root at lo is already excluded,
        # a root at hi is already included. So only hi needs removing. Verified
        # against planted cases (root at lo, at hi, at both) - see
        # scripts/test_sturm.py; an earlier version subtracted at BOTH ends and
        # returned -1 for a polynomial whose only roots are the two endpoints.
        if q.eval(hi) == 0:
            n -= 1
        return n

    def __repr__(self):
        return "(" + " + ".join(f"{a}*phi^{i}" for i, a in enumerate(self.c) if a) + ")"


def poly_divmod(a, b):
    """Exact polynomial long division over Fraction -> (quotient, remainder)."""
    if b.is_zero():
        raise ZeroDivisionError("polynomial division by zero")
    ra = list(a.c)
    q = [Fraction(0)] * max(len(ra) - len(b.c) + 1, 1)
    lb, lead = len(b.c), b.c[-1]
    for i in range(len(ra) - lb, -1, -1):
        if ra[i + lb - 1] == 0:
            continue
        c = ra[i + lb - 1] / lead
        q[i] = c
        for j in range(lb):
            ra[i + j] -= c * b.c[j]
    return Poly(q), Poly(ra)


def poly_gcd(a, b):
    """Monic gcd over Fraction, Euclidean algorithm."""
    while not b.is_zero():
        a, b = b, poly_mod(a, b)
    if a.is_zero():
        return a
    lead = a.c[-1]
    return Poly([x / lead for x in a.c])


def poly_mod(a, b):
    """Exact remainder of a / b over Fraction."""
    a = Poly(a.c[:])
    b = Poly(b.c[:])
    if b.is_zero():
        raise ZeroDivisionError
    out = [Fraction(0)] * max(len(a.c), 1)
    out[:len(a.c)] = a.c[:]
    db, lb = len(b.c) - 1, b.c[-1]
    while True:
        da = len(out) - 1
        while da >= 0 and out[da] == 0:
            da -= 1
        if da < db:
            break
        q = out[da] / lb
        for j, cb in enumerate(b.c):
            out[da - db + j] -= q * cb
    return Poly(out[:db] or [0])


# ------------------------------------------------------------------- economy


def phi_matrix_minus_identity(A):
    """M(phi) = I - phi*A as a matrix of Poly."""
    n = len(A)
    return [[Poly([Fraction(1) if i == j else 0, -Fraction(A[i][j])]) if A[i][j]
             else Poly([Fraction(1) if i == j else 0]) for j in range(n)] for i in range(n)]


def det_poly(M):
    """Exact determinant of a matrix of Poly (Leibniz, n <= 3)."""
    n = len(M)
    if n == 1:
        return M[0][0]
    total = Poly([0])
    for j0 in range(n):
        # expansion along first row, sign by cofactor
        minor = [[M[i][j] for j in range(n) if j != j0] for i in range(1, n)]
        term = det_poly(minor) * M[0][j0]
        total = total + (term if j0 % 2 == 0 else -term)
    return total


def adj_times_l_poly(A, l):
    """[adj(I - phi A) l]_i as Poly for each i.
    (adj M)_{ij} = C_{ji}, the cofactor at row j column i, so the minor drops
    row j and column i. Using C_{ij} instead is a silent bug whenever M is not
    symmetric, which technique matrices generally are not."""
    n = len(A)
    M = phi_matrix_minus_identity(A)
    out = []
    for i in range(n):
        acc = Poly([0])
        for j in range(n):
            minor = [[M[r][c] for c in range(n) if c != i] for r in range(n) if r != j]
            cof = det_poly(minor)
            if (i + j) % 2:
                cof = -cof
            acc = acc + cof * Poly([Fraction(l[j])])
        out.append(acc)
    return out


def perron_bound_float(A):
    """Largest admissible phi = 1/rho(A), where rho is the Perron (spectral)
    radius. For a nonnegative input matrix, det(I - phi A) first vanishes at
    phi = 1/rho(A), so this is the end of the economically admissible range
    (r < R = 1/rho(A) - 1). Computed with numpy eigenvalues for speed; the
    exact-side root counts never rely on this number, only on the interval."""
    import numpy as np
    Af = np.array([[float(x) for x in row] for row in A])
    rho = float(max(abs(z) for z in np.linalg.eigvals(Af)))
    if rho <= 0.0:
        return None
    return 1.0 / rho


def price_curve(A, l, phi):
    """p_0(phi) numerically (w = 1), via numpy solve. None if singular."""
    import numpy as np
    n = len(A)
    M = np.eye(n) - phi * np.array([[float(x) for x in row] for row in A])
    try:
        p = np.linalg.solve(M, np.array([float(x) for x in l]))
    except np.linalg.LinAlgError:
        return None
    return float(p[0])


# -------------------------------------------------------------------- search


def rand_technique(rng, n=3, max_in=2, coef=(1, 2, 3, 4, 5), scale=10):
    """Sparse nonneg input matrix A (a_ij = k/scale) and positive labour.
    A process may use ZERO produced inputs: forbidding that (as an earlier
    version did with randint(1, max_in)) puts a hard floor of one nonzero per
    process and makes the sampler structurally blind to the sparsest
    reswitching pairs."""
    A = []
    for i in range(n):                       # process i produces commodity i
        row = [Fraction(0)] * n
        k = rng.randint(0, max_in)
        for j in rng.sample(range(n), k):
            row[j] = Fraction(rng.choice(coef), scale)
        A.append(row)
    l = [Fraction(rng.choice([1, 2, 3, 4, 5, 6])) for _ in range(n)]
    return A, l


def analyse(al, be):
    """Return dict with switch data for technique pair, or None if not comparable."""
    (Aa, la), (Ab, lb) = al, be
    d_a, d_b = det_poly(phi_matrix_minus_identity(Aa)), det_poly(phi_matrix_minus_identity(Ab))
    n_a, n_b = adj_times_l_poly(Aa, la), adj_times_l_poly(Ab, lb)
    D = n_a[0] * d_b - n_b[0] * d_a
    if D.is_zero():
        return None
    pa, pb = perron_bound_float(Aa), perron_bound_float(Ab)
    if pa is None or pb is None:
        return None
    hi = min(pa, pb)
    if hi <= 1.0 + 1e-9:
        return None
    # exact root count of D in (1, hi) using Fractions for the endpoints
    lo_f, hi_f = Fraction(1), Fraction(int(hi * 1000), 1000)
    if hi_f <= lo_f:
        return None
    cnt = D.roots_in(lo_f, hi_f)
    if cnt < 2:
        return None
    # admissibility sanity check: price *vectors* must stay nonnegative across
    # the common range. Mathematically this is automatic - for phi < 1/rho(A),
    # (I - phi A)^{-1} = sum_k phi^k A^k >= 0 entrywise - so it is an assertion
    # against arithmetic error, not an economic filter. Sampled strictly inside
    # the interval: at the endpoints the system is singular and the solve is
    # meaningless.
    import numpy as np
    for k in range(1, 200):
        phi = 1.0 + (hi - 1.0) * k / 200.0
        for A, l in (al, be):
            n = len(A)
            M = np.eye(n) - phi * np.array([[float(x) for x in row] for row in A])
            try:
                p = np.linalg.solve(M, np.array([float(x) for x in l]))
            except np.linalg.LinAlgError:
                return None
            if np.any(p < -1e-9) or np.any(~np.isfinite(p)):
                return None
    # cheaper technique at both ends of the range, via exact evaluation
    eps_lo = Fraction(1) + Fraction(1, 10 ** 6)
    eps_hi = hi_f - Fraction(1, 10 ** 6)
    if eps_hi <= eps_lo:
        return None

    def cheaper(phi):
        da_, db_ = d_a.eval(phi), d_b.eval(phi)
        if da_ == 0 or db_ == 0:
            return None
        lhs = n_a[0].eval(phi) * db_
        rhs = n_b[0].eval(phi) * da_
        return "A" if lhs < rhs else "B"

    c_lo, c_hi = cheaper(eps_lo), cheaper(eps_hi)
    if c_lo is None or c_hi is None or c_lo != c_hi:
        return None
    return {"D": D, "variations": D.sign_variations(), "sturm_count": cnt,
            "hi": hi, "cheap_lo": c_lo, "cheap_hi": c_hi}


def sparsity(al):
    (A, l) = al
    return sum(1 for row in A for x in row if x != 0)


def main():
    rng = random.Random(20261202)
    best = None
    tried = 0
    for _ in range(40000):
        tried += 1
        al, be = rand_technique(rng), rand_technique(rng)
        if sparsity(al) > 6 or sparsity(be) > 6:
            continue
        got = analyse(al, be)
        if got is None:
            continue
        score = (sparsity(al) + sparsity(be),
                 max((x.denominator for row in al[0] + be[0] for x in row if x), default=1),
                 max(max(x.numerator for row in al[0] + be[0] for x in row if x), 1))
        if best is None or score < best["score"]:
            best = {"al": al, "be": be, "score": score, **got}
            print(f"[{tried} tried] new simplest: score={score} "
                  f"sturm_roots={got['sturm_count']} descartes_bound={got['variations']}")
    if best is None:
        print("no reswitching pair found in the search space")
        return
    print("\n=== simplest reswitching pair found ===")
    for tag, (A, l) in (("alpha", best["al"]), ("beta", best["be"])):
        print(f"technique {tag}:")
        for i, row in enumerate(A):
            print(f"   process {i} (produces commodity {i}): inputs "
                  + ", ".join(f"{x} of {j}" for j, x in enumerate(row) if x)
                  + f" ; labour {l[i]}")
    print(f"switch count (Sturm, exact): {best['sturm_count']}")
    print(f"Descartes upper bound on positive roots: {best['variations']}")
    print(f"common admissible phi < {best['hi']:.6f}  (r < {best['hi']-1:.6f})")
    print(f"cheapest just above r=0: {best['cheap_lo']} ; cheapest near top of range: {best['cheap_hi']}")
    print(f"cost-difference polynomial D(phi) = {best['D']}")

    # independent numeric cross-check 1: numpy's own polynomial root finder
    coeffs_desc = [float(x) for x in reversed(best["D"].c)]
    import numpy as np
    rts = [z for z in np.roots(coeffs_desc) if abs(z.imag) < 1e-9 and z.real > 0]
    in_range = sorted(round(float(z.real), 6) for z in rts if 1.0 < z.real < best["hi"])
    print(f"\nnumpy.roots: positive roots in (1, {best['hi']:.4f}) = {in_range}")

    # independent numeric cross-check 2: sweep the price curves with numpy linalg
    (Aa, la), (Ab, lb) = best["al"], best["be"]
    prev, changes, bounds = None, 0, []
    lo_f, hi_f = 1.0 + 1e-9, best["hi"] - 1e-9
    for phi in np.linspace(lo_f, hi_f, 20001):
        pa_, pb_ = price_curve(Aa, la, float(phi)), price_curve(Ab, lb, float(phi))
        if pa_ is None or pb_ is None:
            continue
        s = "A" if pa_ < pb_ else "B"
        if prev is not None and s != prev:
            changes += 1
            bounds.append(round(float(phi), 6))
        prev = s
    print(f"numpy price sweep (20001 points): {changes} switches at phi ~ {bounds}")
    agree = (best["sturm_count"] == len(in_range) == changes
             and changes >= 2 and best["cheap_lo"] == best["cheap_hi"]
             and best["sturm_count"] <= best["variations"])
    print("ALL THREE ROOT COUNTS AGREE" if agree
          else "COUNTS DISAGREE - do not formalize until reconciled")


if __name__ == "__main__":
    main()
