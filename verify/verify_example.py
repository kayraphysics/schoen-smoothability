#!/usr/bin/env python3
"""Exact check of the genus 3 example in Section 8.

C is a smooth plane quartic x^4 + x^2 q(y,z) + r(y,z) = 0 and A = J(C)/E. The 1-forms coming
from A are y and z, and e is represented by 1/(yz) on {y != 0, z != 0}, up to sign. So

    trace(e.F.G) = sum of the residues at the points y = 0 of the form F G / (yz) * dx/f_y .

In the chart z = 1 we have dx/f_y = -dy/f_x. A monomial x^a y^b z^c with b >= 1 has no pole
at y = 0, and x^a z^(3-a) contributes -(sum of x^a / P'(x) over the roots of P), where
P(x) = f(x, 0, 1). The sum over the roots is computed as a trace in Q[x]/(P).

Checked for the Fermat quartic and for random smooth quartics of this shape: among all pairs
of monomials F (degree 2) and G (degree 1), the trace is non-zero exactly for F = x^2, G = x.

Standard library only, exact rational arithmetic.
"""
import itertools
import random
from fractions import Fraction as Q


def trim(p):
    p = [Q(c) for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def divmod_poly(p, m):
    p, m, quo = trim(p), trim(m), {}
    while len(p) >= len(m):
        c, s = p[-1] / m[-1], len(p) - len(m)
        quo[s] = c
        p = trim([a - (c * m[i - s] if i >= s else 0) for i, a in enumerate(p)])
    return [quo.get(i, Q(0)) for i in range(max(quo, default=-1) + 1)], p


def mul(p, q):
    out = [Q(0)] * max(len(p) + len(q) - 1, 0)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return trim(out)


def add(p, q, c=1):
    n = max(len(p), len(q))
    p, q = list(p) + [0] * (n - len(p)), list(q) + [0] * (n - len(q))
    return trim([Q(a) + c * Q(b) for a, b in zip(p, q)])


def deriv(p):
    return trim([i * c for i, c in enumerate(p)][1:])


def gcd(p, q):
    p, q = trim(p), trim(q)
    while q:
        p, q = q, divmod_poly(p, q)[1]
    return p


def inverse(a, m):
    """Inverse of a in Q[x]/(m), by the extended Euclidean algorithm."""
    r0, r1, s0, s1 = trim(m), divmod_poly(a, m)[1], [], [Q(1)]
    while r1:
        quo, rem = divmod_poly(r0, r1)
        r0, r1, s0, s1 = r1, rem, s1, add(s0, mul(quo, s1), -1)
    assert len(r0) == 1, "not invertible"
    return divmod_poly([c / r0[0] for c in s0], m)[1]


def trace(a, m):
    n, total = len(m) - 1, Q(0)
    for i in range(n):
        col = divmod_poly(mul(a, [0] * i + [1]), m)[1]
        total += col[i] if i < len(col) else 0
    return total


def squarefree_form(p, degree):
    """Is the binary form with dehomogenisation p (variable y, z = 1) free of double roots?"""
    p = trim(p)
    return len(p) >= degree and len(gcd(p, deriv(p))) == 1


def is_smooth(q, r):
    """Singular points have x = 0 and a double root of r, or 2x^2 = -q and one of q^2 - 4r."""
    return squarefree_form(r, 4) and squarefree_form(add(mul(q, q), r, -4), 4)


def trace_of_class(q, r, a, b):
    """Trace of e.x^a y^b z^(3-a-b), up to the common sign of e."""
    if b >= 1:
        return Q(0)
    P = trim([r[0], 0, q[0], 0, 1])
    return -trace(mul([0] * a + [1], inverse(deriv(P), P)), P)


def check(name, q, r):
    assert is_smooth(q, r)
    assert len(gcd([r[0], 0, q[0], 0, 1], [0, 2 * q[0], 0, 4])) == 1, "y = 0 is not transversal"
    quad = [m for m in itertools.product(range(3), repeat=3) if sum(m) == 2]
    lin = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    found = {}
    for F, G in itertools.product(quad, lin):
        v = trace_of_class(q, r, F[0] + G[0], F[1] + G[1])
        if v:
            found[F, G] = v
    assert found == {((2, 0, 0), (1, 0, 0)): Q(-1)}, found
    print(f"{name}: smooth; trace(e.F.G) = -1 for F = x^2, G = x, and 0 for the other 17 pairs")


if __name__ == "__main__":
    random.seed(11)
    # q and r are given by coefficients of 1, y, y^2, ... with z = 1
    check("Fermat quartic x^4+y^4+z^4", [0, 0, 0], [1, 0, 0, 0, 1])
    done = 0
    while done < 8:
        q = [random.randint(-4, 4) for _ in range(3)]
        r = [random.randint(-4, 4) for _ in range(5)]
        if r[0] == 0 or q[0] ** 2 == 4 * r[0] or not is_smooth(q, r):
            continue
        done += 1
        check(f"random quartic {done}, q = {q}, r = {r}", q, r)
    print("all example checks passed")
