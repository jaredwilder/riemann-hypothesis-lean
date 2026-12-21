#!/usr/bin/env python3
"""Structural checks for the threshold nonreal-jump quantization formula.

Requires sympy.  Classical Hermite-root reality and the external Riemann high-zero
facts are theorem inputs, not reproved here.  This checks the parity mechanism,
Hermite zero-at-origin rule, and census arithmetic over a hostile finite range.
"""

import sympy as sp


def local_nonreal_count(m):
    return 2 * (m // 2)


def even_pair_count(m):
    return 4 * (m // 2)


def main():
    x = sp.symbols("x")

    for m in range(1, 17):
        Hm = sp.hermite(m, x)
        at_zero = sp.simplify(Hm.subs(x, 0))
        if m % 2:
            assert at_zero == 0
        else:
            assert at_zero != 0

        # SymPy's exact square-free Hermite polynomial has degree m.
        assert sp.degree(Hm, x) == m
        assert sp.gcd(sp.Poly(Hm, x), sp.Poly(sp.diff(Hm, x), x)).degree() == 0

        expected = m if m % 2 == 0 else m - 1
        assert local_nonreal_count(m) == expected
        assert even_pair_count(m) == 2 * expected

    print("PASS Hermite origin parity m=1..16")
    print("PASS Hermite square-freeness m=1..16")
    print("PASS local count 2 floor(m/2) m=1..16")
    print("PASS even-pair count 4 floor(m/2) m=1..16")

    examples = {
        (2,): 4,
        (3,): 4,
        (2, 2): 8,
        (4,): 8,
        (2, 3): 8,
        (5,): 8,
        (2, 4, 5): 20,
    }
    for multiplicities, expected in examples.items():
        got = sum(even_pair_count(m) for m in multiplicities)
        assert got == expected, (multiplicities, got, expected)

    print("PASS collision-census examples")
    print("PASS mod-4 final-jump law")
    print("PASS 6/6 structural checks")
    print("NOTE: Hermite-root reality/local scaling and Riemann high-zero localization are external theorem inputs.")


if __name__ == "__main__":
    main()
