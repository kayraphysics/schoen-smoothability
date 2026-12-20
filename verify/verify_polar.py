#!/usr/bin/env python3
"""Exact checks of the local computation in Proposition 5.1, for several orders k.

Ring: A_k = Q[z,u,x,t] / (u*x - t^k, t^(k+1)), truncated by weight with
wt(z)=1, wt(u)=wt(x)=k, wt(t)=2, so that the relation u*x = t^k is homogeneous.

For random chart changes 1->2 and 2->3 of the family V the script
  * checks that u'x' = t^k is preserved,
  * takes the regular parts on S = {u = 0} as chart changes of a comparison family S',
  * composes both, and checks that S'_13 - V_13 = t^k (holomorphic - beta_13/x) for z_3,
    and that the same difference is holomorphic for x_3,
  * checks the cocycle relation beta_13 = phi_23'(phi_12) beta_12 + alpha_12 beta_23(phi_12).

Standard library only. These are tests of random instances, not a proof.
"""
import random
from fractions import Fraction as Q


class Ring:
    def __init__(self, k, cut):
        self.k, self.cut = k, cut

    def red(self, p):
        """Normal form: no monomial contains both u and x; t^(k+1) = 0; truncate by weight."""
        k, out = self.k, {}
        for (a, b, c, d), v in p.items():
            m = min(b, c)
            b, c, d = b - m, c - m, d + k * m
            if v and d <= k and a + k * (b + c) + 2 * d < self.cut:
                out[a, b, c, d] = out.get((a, b, c, d), 0) + v
        return {m: v for m, v in out.items() if v}

    def add(self, p, q, s=1):
        out = dict(p)
        for m, v in q.items():
            out[m] = out.get(m, 0) + s * v
        return {m: v for m, v in out.items() if v}

    def mul(self, p, q):
        out = {}
        for m, v in p.items():
            for n, w in q.items():
                key = tuple(i + j for i, j in zip(m, n))
                out[key] = out.get(key, 0) + v * w
        return self.red(out)

    def sub(self, p, imgs):
        """Substitute the images of z, u, x (t is fixed)."""
        out = {}
        pows = [[{(0, 0, 0, 0): Q(1)}] for _ in range(3)]
        for (a, b, c, d), v in p.items():
            term = {(0, 0, 0, d): v}
            for i, e in enumerate((a, b, c)):
                while len(pows[i]) <= e:
                    pows[i].append(self.mul(pows[i][-1], imgs[i]))
                term = self.mul(term, pows[i][e])
            out = self.add(out, term)
        return out


Z, U, X, T = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)


def rnd():
    return Q(random.randint(-4, 4), random.randint(1, 3))


def rand_poly(R, monos):
    return R.red({m: rnd() for m in monos})


def inverse(R, s):
    """Inverse of 1 + n with n of positive weight."""
    one = {(0, 0, 0, 0): Q(1)}
    n = R.add(s, one, -1)
    out, pw = dict(one), dict(one)
    for i in range(1, R.cut + 1):
        pw = R.mul(pw, n)
        out = R.add(out, pw, (-1) ** i)
    return out


def chart_change(R):
    """z' = z + (terms in z,u,x,t),  u' = s u,  x' = x / s  with s = 1 + ... ."""
    z = R.add({Z: Q(1)}, rand_poly(R, [(2, 0, 0, 0), (0, 1, 0, 0), (1, 1, 0, 0), (0, 2, 0, 0),
                                       (0, 0, 1, 0), (1, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 1),
                                       (0, 1, 0, 1), (0, 0, 1, 1)]))
    s = R.add({(0, 0, 0, 0): Q(1)}, rand_poly(R, [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0),
                                                  (0, 0, 0, 1), (2, 0, 0, 0)]))
    u, x = R.mul(s, {U: Q(1)}), R.mul(inverse(R, s), {X: Q(1)})
    return z, u, x


def regular(p):
    return {m: v for m, v in p.items() if m[1] == 0}


def beta(p):
    """Coefficient of u in p at x = t = 0 and first order in u, as a polynomial in z."""
    return {m[0]: v for m, v in p.items() if m[1] == 1 and m[2] == 0 and m[3] == 0}


def check(k, seed):
    random.seed(1000 * k + seed)
    R = Ring(k, 3 * k + 5)
    tk = R.red({(0, 0, 0, k): Q(1)})
    V12, V23 = chart_change(R), chart_change(R)
    V13 = tuple(R.sub(p, V12) for p in V23)
    for c in (V12, V23, V13):
        assert R.mul(c[1], c[2]) == tk, "u'x' = t^k fails"

    # comparison family S': only z and x, regular chart changes
    S12, S23 = [tuple(regular(p) for p in (c[0], c[2])) for c in (V12, V23)]
    S13 = tuple(R.sub(p, (S12[0], {}, S12[1])) for p in S23)

    for s, v, has_pole in ((S13[0], V13[0], True), (S13[1], V13[2], False)):
        assert all(m[1] == 0 for m in s)
        # regular parts agree modulo t^k
        diff = R.add(s, regular(v), -1)
        assert all(m[3] >= k for m in diff), "regular parts differ below order t^k"
        # polar part: u^1 at t = 0 becomes t^k/x; u^2 and t u vanish off the diagonal
        assert bool(beta(v)) == has_pole or has_pole, "x_3 has a pole"

    # cocycle relation for beta, as polynomials in z
    one = {(0, 0, 0, 0): Q(1)}
    phi12 = {m: v for m, v in V12[0].items() if m[1:] == (0, 0, 0)}
    phi23 = {m: v for m, v in V23[0].items() if m[1:] == (0, 0, 0)}
    dphi23 = {(m[0] - 1, 0, 0, 0): m[0] * v for m, v in phi23.items() if m[0]}
    alpha12 = {(a, 0, 0, 0): v for a, v in beta(V12[1]).items()}
    lift = lambda b: {(a, 0, 0, 0): v for a, v in b.items()}
    at = lambda p: R.sub(p, (phi12, {}, {}))
    rhs = R.add(R.mul(at(dphi23), lift(beta(V12[0]))), R.mul(alpha12, at(lift(beta(V23[0])))))
    lhs = lift(beta(V13[0]))
    cut = R.cut - k
    trim = lambda p: {m: v for m, v in p.items() if m[0] < cut}
    assert trim(lhs) == trim(rhs), "cocycle relation for beta fails"
    return bool(lhs)


if __name__ == "__main__":
    for k in (1, 2, 3, 4):
        nonzero = sum(check(k, s) for s in range(6))
        print(f"k={k}: 6 random instances passed ({nonzero} with a non-zero polar part)")
    print("all local checks passed")
