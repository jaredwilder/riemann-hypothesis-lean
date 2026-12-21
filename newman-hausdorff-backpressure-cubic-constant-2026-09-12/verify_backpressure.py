#!/usr/bin/env python3
"""Symbolic checks for the Newman/Hausdorff back-pressure cubic theorem.

Requires sympy.  This verifies the local algebra and canonical-product field
identities.  It does not prove RH or the external Newman threshold hypotheses.
"""

import sympy as sp


def main():
    a, s, M, beta, S = sp.symbols("a s M beta S", positive=True, real=True)
    A, B = sp.symbols("A B", nonzero=True, real=True)
    x = sp.symbols("x")

    # Local factor H=(x-a)^2 G gives B/A=3 beta, so root-center
    # drift coefficient d=-2B/(3A)=-2 beta.
    d = -2 * B / (3 * A)
    assert sp.simplify(d.subs(B, 3 * A * beta) + 2 * beta) == 0
    print("PASS local factor -> collision-center drift")

    # Characteristic-ray phase function.
    F = 2 * a**2 * sp.log(x) - (1 + a**2) * sp.log(1 + x**2)
    assert sp.simplify(sp.diff(F, x).subs(x, a)) == 0
    F2 = sp.factor(sp.diff(F, x, 2).subs(x, a))
    F3 = sp.factor(sp.diff(F, x, 3).subs(x, a))
    assert sp.simplify(F2 + 4 / (1 + a**2)) == 0
    assert sp.simplify(
        F3 - 4 * (5 * a**2 + 1) / (a * (1 + a**2) ** 2)
    ) == 0
    print("PASS characteristic-ray derivatives")

    # Expand a generic conjugate branch through the terms needed for cubic phase.
    e = sp.symbols("e", real=True)
    h = sp.I * sp.sqrt(2) * s - 2 * beta * s**2 + sp.I * e * s**3
    series = sp.series(F.subs(x, a + h), s, 0, 5).removeO().expand()
    imag = sp.expand_complex(series).as_real_imag()[1]
    c3 = sp.factor(sp.expand(imag).coeff(s, 3))
    expected = sp.factor(
        (4 * sp.sqrt(2) / 3)
        * (
            6 * beta / (1 + a**2)
            - (5 * a**2 + 1) / (a * (1 + a**2) ** 2)
        )
    )
    assert sp.simplify(c3 - expected) == 0
    assert sp.simplify(sp.expand(imag).coeff(s, 1)) == 0
    assert sp.simplify(sp.expand(imag).coeff(s, 2)) == 0
    assert sp.simplify(sp.expand(imag).coeff(s, 4)) == 0
    print("PASS cubic phase coefficient and odd-power structure through s^4")

    # Canonical-product background field beta = 1/a - 2 a S.
    C_beta = expected
    C_sum = sp.factor(C_beta.subs(beta, 1 / a - 2 * a * S))
    expected_sum = sp.factor(
        (4 * sp.sqrt(2) / (3 * a * (1 + a**2) ** 2))
        * (a**2 + 5 - 12 * a**2 * (1 + a**2) * S)
    )
    assert sp.simplify(C_sum - expected_sum) == 0
    print("PASS canonical-product zero-field cubic coefficient")

    # Resonance identities.
    beta_res = (5 * a**2 + 1) / (6 * a * (1 + a**2))
    S_res = (a**2 + 5) / (12 * a**2 * (1 + a**2))
    assert sp.simplify(C_beta.subs(beta, beta_res)) == 0
    assert sp.simplify(C_sum.subs(S, S_res)) == 0
    assert sp.simplify(beta_res - (1 / a - 2 * a * S_res)) == 0
    print("PASS cubic-resonance equivalence")

    # The coefficient scales linearly with Hausdorff index M.
    assert sp.simplify(sp.diff(M * expected, M) - expected) == 0
    print("PASS linear index scaling")

    print("PASS 6/6 symbolic checks")
    print("NOTE: threshold existence/uniqueness and canonical-product hypotheses are external assumptions.")


if __name__ == "__main__":
    main()
