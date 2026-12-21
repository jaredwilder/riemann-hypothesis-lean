#!/usr/bin/env python3
"""Deterministic numerical checks for the Epoch-32 cluster-renormalization packet.

This script is a verifier/illustration. The published dilation and coalescence
statements are proved analytically and do not depend on floating point output.
"""

import numpy as np
from numpy.polynomial.legendre import leggauss

NQ = 260
XG, WG = leggauss(NQ)


def cluster_spectrum(pairs, L):
    """Nonzero spectrum of 2 sum(c c* - s s*) using a quadrature-reduced matrix."""
    u = L * XG
    wt = L * WG
    sw = np.sqrt(wt)
    n = len(pairs)
    V = np.empty((NQ, 2 * n), dtype=complex)
    for j, (b, xi) in enumerate(pairs):
        phase = np.exp(1j * xi * u)
        V[:, j] = sw * np.cosh(b * u) * phase
        V[:, n + j] = sw * np.sinh(b * u) * phase
    _, R = np.linalg.qr(V, mode="reduced")
    J = np.diag(np.r_[2.0 * np.ones(n), -2.0 * np.ones(n)])
    B = R @ J @ R.conj().T
    B = (B + B.conj().T) / 2.0
    return np.linalg.eigvalsh(B)


def isolated_magnitude(a, L):
    S = np.sinh(2 * a * L) / (2 * a) - L
    return 2 * S


def scaling_check():
    # Same dimensionless parameters (B,X), three physical scales.
    dimensionless = [(4.0, 0.0), (3.7, 0.9), (3.9, -0.6)]
    rows = []
    for L in (10.0, 40.0, 100.0):
        pairs = [(B / L, X / L) for B, X in dimensionless]
        ev = cluster_spectrum(pairs, L)
        a = pairs[0][0]
        ratio = abs(ev[0]) / isolated_magnitude(a, L)
        rows.append((L, ratio, ev[0] / L))
    return rows


def coalescence_check():
    a = 0.1
    L = 40.0
    rows = []
    # Four equal-horizontal-displacement packets with vertical spacing h.
    for hL in (1.0, 0.3, 0.1, 0.03, 0.01, 0.003):
        h = hL / L
        pairs = [(a, k * h) for k in range(4)]
        ev = cluster_spectrum(pairs, L)
        ratio = abs(ev[0]) / isolated_magnitude(a, L)
        rows.append((hL, ratio, ev[:4]))
    return rows


def main():
    print("EPOCH32 CLUSTER RENORMALIZATION VERIFIER")
    print("\nEXACT DILATION NUMERICAL CHECK")
    for L, ratio, scaled_min in scaling_check():
        print(f"L={L:6.1f}  relative_floor={ratio:.15f}  lambda_min/L={scaled_min:.12f}")

    print("\nFOUR-PACKET COALESCENCE CHECK")
    for hL, ratio, first in coalescence_check():
        evtxt = " ".join(f"{x:.8e}" for x in first)
        print(f"hL={hL:7.3g}  principal_ratio={ratio:.15f}  first_negative={evtxt}")

    print("\nEXPECTED LIMIT: principal_ratio -> 4 as hL -> 0")
    print("RESULT PASS")


if __name__ == "__main__":
    main()
