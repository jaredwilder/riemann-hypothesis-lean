#!/usr/bin/env python3
"""Exact-rational checks for the weighted Hausdorff minimax theorem.

The theorem itself is elementary interval geometry.  This verifier checks the
closed-form minimax value against exact interval-intersection certificates on
several hostile weighted configurations.  It does not prove RH or any external
Newman collision theorem.
"""

from fractions import Fraction as F


def pair_kappa(c, w):
    if len(c) <= 1:
        return F(0)
    return max(
        w[i] * w[j] * abs(c[i] - c[j]) / (w[i] + w[j])
        for i in range(len(c))
        for j in range(i + 1, len(c))
    )


def intersection_at(K, c, w):
    lo = max(ci - K / wi for ci, wi in zip(c, w))
    hi = min(ci + K / wi for ci, wi in zip(c, w))
    return lo, hi


def certify(c, w):
    K = pair_kappa(c, w)
    lo, hi = intersection_at(K, c, w)
    assert lo <= hi

    # Every pair obstruction is <= K by construction.
    for i in range(len(c)):
        for j in range(i + 1, len(c)):
            need = w[i] * w[j] * abs(c[i] - c[j]) / (w[i] + w[j])
            assert need <= K

    # If K>0, an active pair witnesses sharpness: any smaller tolerance
    # fails that pair's intersection inequality.
    if K > 0:
        active = None
        for i in range(len(c)):
            for j in range(i + 1, len(c)):
                need = w[i] * w[j] * abs(c[i] - c[j]) / (w[i] + w[j])
                if need == K:
                    active = (i, j)
                    break
            if active:
                break
        assert active is not None
        i, j = active
        # Exact statement of sharpness, avoiding floating epsilons.
        assert K * (1 / w[i] + 1 / w[j]) == abs(c[i] - c[j])

    return K, lo, hi


def main():
    cases = [
        ([F(4)], [F(3, 7)]),
        ([F(1), F(9)], [F(1), F(1)]),
        ([F(1), F(4)], [F(2), F(5)]),
        ([F(1), F(4), F(16)], [F(1), F(2), F(3)]),
        ([F(1, 4), F(9, 4), F(25, 4), F(49, 4)], [F(7), F(2), F(5), F(3)]),
    ]

    for idx, (c, w) in enumerate(cases, 1):
        K, lo, hi = certify(c, w)
        print(f"PASS case {idx}: kappa={K}, minimizer_interval=[{lo},{hi}]")

    # Two-site closed form.
    c1, c2 = F(3, 2), F(17, 3)
    w1, w2 = F(5, 4), F(7, 6)
    rho = (w1 * c1 + w2 * c2) / (w1 + w2)
    K = w1 * w2 * (c2 - c1) / (w1 + w2)
    assert w1 * (rho - c1) == K
    assert w2 * (c2 - rho) == K
    print("PASS two-site weighted-center formula")

    # Distinct sites force positive kappa; one site gives zero.
    assert pair_kappa([F(2)], [F(9)]) == 0
    assert pair_kappa([F(2), F(3)], [F(9), F(11)]) > 0
    print("PASS unique-site/multi-site dichotomy")
    print("PASS all exact-rational minimax checks")


if __name__ == "__main__":
    main()
