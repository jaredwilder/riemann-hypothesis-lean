#!/usr/bin/env python3
"""Symbolic checks for the positive Fourier-kernel simultaneous-collision control.

Requires sympy.  The proof that cos(z)=c has only real zeros for |c|<1 is
analytic and stated in the README; this script verifies all algebraic identities,
the heat PDE, threshold multiplicity, and representative zero equations.
"""

import sympy as sp


def main():
    z, t = sp.symbols("z t", real=False)
    H = sp.Rational(1, 2) * (1 + sp.exp(4*t) * sp.cos(2*z))

    assert sp.simplify(sp.diff(H, t) + sp.diff(H, z, 2)) == 0
    print("PASS exact backward heat equation")

    assert sp.simplify(H.subs(t, 0) - sp.cos(z)**2) == 0
    print("PASS threshold identity H_0=cos(z)^2")

    k = sp.symbols("k", integer=True)
    zk = sp.pi/2 + k*sp.pi
    assert sp.simplify(H.subs({t: 0, z: zk})) == 0
    assert sp.simplify(sp.diff(H, z).subs({t: 0, z: zk})) == 0
    assert sp.simplify(sp.diff(H, z, 2).subs({t: 0, z: zk})) != 0
    print("PASS infinitely many threshold double zeros")

    # Positive even measure weights: 1/2 at 0 and 1/4 at +/-2.
    fourier = (
        sp.Rational(1, 2)
        + sp.Rational(1, 4) * sp.exp(4*t) * sp.exp(2*sp.I*z)
        + sp.Rational(1, 4) * sp.exp(4*t) * sp.exp(-2*sp.I*z)
    )
    assert sp.simplify(sp.expand_complex(fourier - H)) == 0
    print("PASS positive-even discrete Fourier representation")

    # The zero equation is exactly cos(2z)=-exp(-4t).
    zero_equation_residual = sp.simplify(
        H - sp.Rational(1, 2)*sp.exp(4*t)*(sp.cos(2*z) + sp.exp(-4*t))
    )
    assert zero_equation_residual == 0
    print("PASS exact zero equation")

    print("PASS 5/5 symbolic checks")


if __name__ == "__main__":
    main()
