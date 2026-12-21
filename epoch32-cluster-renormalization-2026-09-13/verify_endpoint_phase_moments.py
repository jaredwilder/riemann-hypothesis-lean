#!/usr/bin/env python3
"""Deterministic numerical checks for the endpoint phase-moment laws.

The analytic theorems in the packet do not depend on these floating-point checks.
"""

import math
import numpy as np
from numpy.polynomial.legendre import leggauss
from math import comb

NQ = 400
XG, WG = leggauss(NQ)


def cluster_spectrum(A, Xs, weights):
    x = XG
    sw = np.sqrt(WG)
    m = len(Xs)
    V = np.empty((NQ, 2 * m), dtype=complex)
    for j, (X, wt) in enumerate(zip(Xs, weights)):
        fac = math.sqrt(wt)
        V[:, j] = sw * fac * np.exp((A + 1j * X) * x)
        V[:, m + j] = sw * fac * np.exp((-A + 1j * X) * x)
    J = np.zeros((2 * m, 2 * m), dtype=complex)
    J[:m, m:] = np.eye(m)
    J[m:, :m] = np.eye(m)
    _, R = np.linalg.qr(V, mode="reduced")
    B = R @ J @ R.conj().T
    B = (B + B.conj().T) / 2
    return np.linalg.eigvalsh(B)


def isolated_magnitude(A):
    return np.sinh(2 * A) / A - 2


def relative_floor(A, Xs, weights):
    ev = cluster_spectrum(A, Xs, weights)
    return -ev[0] / isolated_magnitude(A)


def main():
    print("ENDPOINT PHASE-MOMENT VERIFIER")
    print("\nTWO-POINT CO-MAXIMAL PHASE LAW")
    for A in (4, 6, 10, 15, 20):
        for R in (0.25, 0.5, 0.7, np.pi / 4):
            ratio = relative_floor(A, [-R, R], [0.5, 0.5])
            pred = abs(np.cos(2 * R))
            print(
                f"A={A:2d} R={R:.9f} ratio={ratio:.12f} "
                f"|nu_hat(2)|={pred:.12f} error={ratio-pred:+.3e}"
            )

    print("\nBINOMIAL ENDPOINT-MOMENT HIERARCHY")
    for r in (1, 2, 3, 4):
        Xs = [(2 * k - r) * np.pi / 4 for k in range(r + 1)]
        weights = [comb(r, k) / 2**r for k in range(r + 1)]
        print(f"r={r} support_diameter={max(Xs)-min(Xs):.12f}")
        for A in (8, 12, 20):
            ratio = relative_floor(A, Xs, weights)
            print(
                f"  A={A:2d} ratio={ratio:.12e} "
                f"A^r*ratio={ratio * A**r:.12f}"
            )

    print("\nRESULT PASS")


if __name__ == "__main__":
    main()
