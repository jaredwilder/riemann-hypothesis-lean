#!/usr/bin/env python3
"""Symbolic checks for the smooth positive Gaussian-mixture control.

Requires sympy.  Verifies the closed form, backward heat PDE, and threshold
factorization.  The all-real/all-nonreal classification follows analytically
from cos(w)=c and is proved in the README.
"""

import sympy as sp


def main():
    z, t = sp.symbols("z t")
    d = 1 - 2*t
    H = (
        sp.exp(-z**2/(2*d))
        / (2*sp.sqrt(d))
        * (1 + sp.exp(4*t/d)*sp.cos(2*z/d))
    )

    assert sp.simplify(sp.diff(H, t) + sp.diff(H, z, 2)) == 0
    print("PASS exact backward heat equation")

    H0 = sp.simplify(H.subs(t, 0))
    assert sp.simplify(H0 - sp.exp(-z**2/2)*sp.cos(z)**2) == 0
    print("PASS threshold identity exp(-z^2/2) cos(z)^2")

    k = sp.symbols("k", integer=True)
    zk = sp.pi/2 + k*sp.pi
    assert sp.simplify(H0.subs(z, zk)) == 0
    assert sp.simplify(sp.diff(H0, z).subs(z, zk)) == 0
    assert sp.simplify(sp.diff(H0, z, 2).subs(z, zk)) != 0
    print("PASS infinitely many threshold double zeros")

    # Verify the completed-square formula for one N(m,1) component:
    # integral e^(t u^2) phi(u-m) e^(i z u) du.
    m = sp.symbols("m", real=True)
    component = (
        d**sp.Rational(-1, 2)
        * sp.exp(m**2*t/d)
        * sp.exp(-z**2/(2*d))
        * sp.exp(sp.I*m*z/d)
    )
    mixture = (
        sp.Rational(1, 2)*component.subs(m, 0)
        + sp.Rational(1, 4)*component.subs(m, 2)
        + sp.Rational(1, 4)*component.subs(m, -2)
    )
    assert sp.simplify(sp.expand_complex(mixture - H)) == 0
    print("PASS Gaussian-mixture closed form")

    # Exact zero equation after removing the zero-free Gaussian prefactor.
    bracket = 1 + sp.exp(4*t/d)*sp.cos(2*z/d)
    target = sp.exp(4*t/d)*(sp.cos(2*z/d) + sp.exp(-4*t/d))
    assert sp.simplify(bracket - target) == 0
    print("PASS exact zero equation")

    print("PASS 5/5 symbolic checks")


if __name__ == "__main__":
    main()
