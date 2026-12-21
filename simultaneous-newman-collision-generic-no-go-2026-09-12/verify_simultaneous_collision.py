#!/usr/bin/env python3
"""Exact control for simultaneous heat-flow collision sites.

Requires sympy. Verifies the PDE, the t=0 factorization, and exact Sturm root
counts at rational times +/-1/10000 for the two-site control polynomial.
"""

import sympy as sp


def main():
    x, t, y = sp.symbols("x t y", real=True)
    P0 = (x**2 - 1)**2 * (x**2 - 4)**2
    Pt = sum(
        (-t)**k / sp.factorial(k) * sp.diff(P0, x, 2*k)
        for k in range(5)
    )
    Pt = sp.expand(Pt)

    # Exact heat equation and threshold factorization.
    assert sp.expand(sp.diff(Pt, t) + sp.diff(Pt, x, 2)) == 0
    assert sp.factor(Pt.subs(t, 0) - P0) == 0
    print("PASS exact backward heat equation")
    print("PASS simultaneous double-zero factorization at t=0")

    # Since Pt is even, write Pt(x)=Qt(x^2) exactly.
    p = sp.Poly(Pt, x)
    coeff = {mon[0]: c for mon, c in p.terms()}
    Qt = sp.Poly(
        sum(coeff.get(2*j, 0) * y**j for j in range(5)),
        y,
        domain=sp.QQ.frac_field(t),
    )
    assert sp.expand(Qt.as_expr().subs(y, x**2) - Pt) == 0
    print("PASS exact even reduction Pt(x)=Qt(x^2)")

    tp = sp.Rational(1, 10000)
    tm = -tp
    Qp = sp.Poly(Qt.as_expr().subs(t, tp), y, domain=sp.QQ)
    Qm = sp.Poly(Qt.as_expr().subs(t, tm), y, domain=sp.QQ)

    # Exact Sturm counts, no floating-point root classification.
    real_p = Qp.count_roots(-sp.oo, sp.oo)
    pos_p = Qp.count_roots(0, sp.oo)
    real_m = Qm.count_roots(-sp.oo, sp.oo)

    assert real_p == 4
    assert pos_p == 4
    assert real_m == 0
    print("PASS t=+1/10000: Q has exactly 4 positive real roots -> P has 8 real roots")
    print("PASS t=-1/10000: Q has 0 real roots -> P has 0 real roots")

    # Discriminants are nonzero at both test times, excluding multiplicity
    # ambiguity in the exact counts.
    assert Qp.discriminant() != 0
    assert Qm.discriminant() != 0
    print("PASS both rational-time controls are square-free")

    expected = (
        x**8 + (-56*t - 10)*x**6
        + (840*t**2 + 300*t + 33)*x**4
        + (-3360*t**3 - 1800*t**2 - 396*t - 40)*x**2
        + 1680*t**4 + 1200*t**3 + 396*t**2 + 80*t + 16
    )
    assert sp.expand(Pt - expected) == 0
    print("PASS published coefficient formula")
    print("PASS 7/7 exact checks")


if __name__ == "__main__":
    main()
