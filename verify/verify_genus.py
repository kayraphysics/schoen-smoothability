#!/usr/bin/env python3
"""Exact rank checks for Section 6: why the obstruction needs g >= 3.

Let W be a two-dimensional base point free subspace of H^0(K), giving
0 -> K^-1 -> O^2 -> K -> 0 with class e in H^1(K^-2) = H^0(K^3)^*.
The kernel of e on H^0(K^3) is W * H^0(K^2), of codimension one.
So e.F.G != 0 for some F, G exactly when H^0(K) * H^0(K^2) is larger than W * H^0(K^2).

Checked: hyperelliptic curves y^2 = f(x) for g = 2..8 and the Fermat quartic (g = 3).
In the paper W is the space of 1-forms coming from the abelian surface; here W is any
base point free pencil, so this tests the algebra of Section 6 and not a specific pair (A, C).

Standard library only, exact rational arithmetic.
"""
import itertools
import random
from fractions import Fraction as Q


def rank(rows):
    rows = [{k: Q(v) for k, v in r.items() if v} for r in rows]
    r, piv = 0, {}
    for row in rows:
        while row:
            c = min(row)
            if c not in piv:
                lead = row[c]
                piv[c] = {k: v / lead for k, v in row.items()}
                r += 1
                break
            f = row[c]
            for k, v in piv[c].items():
                nv = row.get(k, 0) - f * v
                if nv:
                    row[k] = nv
                else:
                    row.pop(k, None)
    return r


def poly_gcd_degree(p, q):
    """Degree of gcd of two polynomials given as coefficient lists (low to high)."""
    def trim(a):
        while a and a[-1] == 0:
            a.pop()
        return a
    p, q = trim([Q(c) for c in p]), trim([Q(c) for c in q])
    while q:
        while len(p) >= len(q):
            f, s = p[-1] / q[-1], len(p) - len(q)
            for i, c in enumerate(q):
                p[i + s] -= f * c
            p.pop()
            trim(p)
            if not p:
                break
        p, q = q, p
    return len(p) - 1


def hyperelliptic(g):
    """H^0(mK) = polys of degree <= m(g-1), plus y * polys of degree <= m(g-1)-g-1."""
    H = lambda m: [(i, 0) for i in range(m * (g - 1) + 1)] + \
                  [(i, 1) for i in range(m * (g - 1) - g)]
    while True:
        W = [[random.randint(-5, 5) for _ in range(g)] for _ in range(2)]
        if any(w[-1] for w in W) and poly_gcd_degree(list(W[0]), list(W[1])) == 0:
            break
    mul = lambda w, b: {(i + b[0], b[1]): c for i, c in enumerate(w) if c}
    unit = lambda i: [int(j == i) for j in range(g)]
    small = rank([mul(w, b) for w in W for b in H(2)])
    full = rank([mul(unit(i), b) for i in range(g) for b in H(2)])
    return len(H(1)), len(H(2)), len(H(3)), small, full


def fermat_quartic():
    """Canonical ring of x^4 + y^4 + z^4 = 0; in degree <= 3 there is no relation."""
    mon = lambda d: [m for m in itertools.product(range(d + 1), repeat=3) if sum(m) == d]
    mul = lambda a, b: {tuple(i + j for i, j in zip(a, b)): 1}
    W = [(1, 0, 0), (0, 1, 0)]  # x = y = 0 does not meet the curve
    small = rank([mul(w, b) for w in W for b in mon(2)])
    full = rank([mul(a, b) for a in mon(1) for b in mon(2)])
    return len(mon(1)), len(mon(2)), len(mon(3)), small, full


if __name__ == "__main__":
    random.seed(7)
    cases = [(f"hyperelliptic g={g}", g, hyperelliptic(g)) for g in range(2, 9)]
    cases.append(("Fermat quartic g=3", 3, fermat_quartic()))
    print(f"{'curve':22}{'h0(K)':>7}{'h0(2K)':>8}{'h0(3K)':>8}{'W*H0(2K)':>10}{'H0(K)*H0(2K)':>14}  obstruction")
    for name, g, (h1, h2, h3, small, full) in cases:
        assert (h1, h2, h3) == (g, 3 * g - 3, 5 * g - 5)
        assert small == h3 - 1, "the kernel of e should have codimension one"
        assert full == (h3 if g >= 3 else h3 - 1)
        print(f"{name:22}{h1:>7}{h2:>8}{h3:>8}{small:>10}{full:>14}  {'non-zero' if full > small else 'zero'}")
    print("all rank checks passed")
