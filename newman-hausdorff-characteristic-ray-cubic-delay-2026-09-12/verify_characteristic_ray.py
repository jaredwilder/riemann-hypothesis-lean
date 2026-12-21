#!/usr/bin/env python3
"""Symbolic checks for the Newman–Hausdorff characteristic-ray theorem.

Requires sympy.  These checks certify the algebraic identities used in the
public note; they do not prove the Riemann Hypothesis or the external
heat-flow facts cited by the note.
"""

import sympy as sp


def main():
    x = sp.symbols("x", positive=True, real=True)
    a, xi, M, Delta, A, B = sp.symbols(
        "a xi M Delta A B", positive=True, real=True
    )

    q = a**2 * M + Delta
    N = M + q
    L = 2 * q * sp.log(x) - N * sp.log(1 + x**2)

    # Exact logarithmic derivative.
    target_d1 = 2 * (q - M * x**2) / (x * (1 + x**2))
    assert sp.simplify(sp.diff(L, x) - target_d1) == 0
    print("PASS exact logarithmic derivative")

    # At x=a the derivative depends only on distance from the ray.
    d1a = sp.simplify(sp.diff(L, x).subs(x, a))
    assert sp.simplify(d1a - 2 * Delta / (a * (1 + a**2))) == 0
    print("PASS characteristic-ray cancellation")

    # With x=a+2 i xi s+..., the first-order phase coefficient is
    # 2 xi times dL/dx(a).
    phase1 = sp.factor(2 * xi * d1a)
    expected_phase1 = 4 * xi * Delta / (a * (1 + a**2))
    assert sp.simplify(phase1 - expected_phase1) == 0
    print("PASS first-order full-lattice phase coefficient")

    # Exact-ray second and third logarithmic derivatives.
    Lc = sp.simplify(L.subs(Delta, 0))
    L2 = sp.factor(sp.diff(Lc, x, 2).subs(x, a))
    L3 = sp.factor(sp.diff(Lc, x, 3).subs(x, a))
    assert sp.simplify(L2 + 4 * M / (1 + a**2)) == 0
    assert sp.simplify(
        L3 - 4 * M * (5 * a**2 + 1) / (a * (1 + a**2) ** 2)
    ) == 0
    print("PASS characteristic-ray second/third derivatives")

    # Double collision under H_t=-H_xx:
    # x=a+i sqrt(2) s+d s^2+..., d=-2 B/(3A).
    d = -2 * B / (3 * A)
    assert sp.simplify(A * d + sp.Rational(2, 3) * B) == 0
    print("PASS double-collision second-order root drift")

    # Cubic phase coefficient on exact characteristic ray.
    c = sp.sqrt(2)
    cubic = sp.factor(c * d * L2 - c**3 * L3 / 6)
    expected_cubic = sp.factor(
        (4 * sp.sqrt(2) / 3)
        * M
        * (
            2 * B / (A * (1 + a**2))
            - (5 * a**2 + 1) / (a * (1 + a**2) ** 2)
        )
    )
    assert sp.simplify(cubic - expected_cubic) == 0
    print("PASS explicit cubic phase coefficient")

    print("PASS 6/6 algebraic checks")
    print("NOTE: external Newman/Hermite collision facts are assumptions here.")


if __name__ == "__main__":
    main()
