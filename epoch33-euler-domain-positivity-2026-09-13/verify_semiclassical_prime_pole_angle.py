#!/usr/bin/env python3
"""Deterministic numerical receipt for the semiclassical prime/pole angle.

This is evidence for SEMICLASSICAL-PRIME-POLE-ANGLE.md, not the proof.
It evaluates L_n^(-1) by its exact three-term recurrence using mpmath,
forms the normalized active-prime row span, and projects the exact optimal-center
pole vector onto it.
"""

import math
import numpy as np
import mpmath as mp

mp.mp.dps = 80

A = 0.4
TAU = 1.25
SIGMA = 0.25
Q = 3.2
C_VALUES = [100, 200, 400, 800, 1200, 1600, 2400]


def prime_powers_upto(X):
    N = int(math.floor(X))
    sieve = [True] * (N + 1)
    primes = []
    for i in range(2, N + 1):
        if sieve[i]:
            primes.append(i)
            if i * i <= N:
                for j in range(i * i, N + 1, i):
                    sieve[j] = False
    out = set()
    for p in primes:
        v = p
        while v <= X + 1e-12:
            out.add(v)
            v *= p
    return sorted(out)


def laguerre_minus1_block(x, n0, J):
    """Return normalized ((-1)^k L_k^(-1)(x)) for k=n0,...,n0+J."""
    maxn = n0 + J
    seq = [mp.mpf(1)]
    if maxn >= 1:
        seq.append(-mp.mpf(x))
    for n in range(1, maxn):
        # (n+1)L_{n+1}^{(-1)} = (2n-x)L_n^{(-1)}-(n-1)L_{n-1}^{(-1)}
        nxt = ((2 * n - mp.mpf(x)) * seq[-1] - (n - 1) * seq[-2]) / (n + 1)
        seq.append(nxt)
    vals = [((-1) ** (n0 + j)) * seq[n0 + j] for j in range(J + 1)]
    norm = mp.sqrt(mp.fsum(v * v for v in vals))
    return np.array([float(v / norm) for v in vals], dtype=float)


def one_run(c):
    n0 = int(round(TAU * c))
    J = int(round(SIGMA * c))
    X = math.exp(Q)
    nodes = prime_powers_upto(X)

    rows = []
    for m in nodes:
        x = 2 * c * math.log(m)
        rows.append(laguerre_minus1_block(x, n0, J))
    V = np.vstack(rows)

    # Orthonormal basis for the numerical row span.
    _, svals, vh = np.linalg.svd(V, full_matrices=False)
    rank = int(np.sum(svals > 1e-10 * svals[0]))
    B = vh[:rank, :]

    # Exact optimal center c=|a+i gamma|.
    gamma = math.sqrt(c * c - A * A)
    u = A + 1j * gamma
    r = (c - u) / (c + u)
    q = 1 / r
    p = q ** np.arange(J + 1)
    p /= np.linalg.norm(p)

    proj = B.conj().T @ (B @ p)
    proj_norm = float(np.linalg.norm(proj))
    resid = float(np.linalg.norm(p - proj))
    smallest = float(svals[rank - 1])
    return n0, J, len(nodes), rank, proj_norm, resid, smallest


def main():
    print(f"a={A} tau={TAU} sigma={SIGMA} Q={Q} X={math.exp(Q):.8f}")
    print("Q > 2(tau+sigma):", Q > 2 * (TAU + SIGMA))
    print()
    print("c      n      J    M rank   projection       distance         proj*sqrt(c)   row-smin")
    for c in C_VALUES:
        n0, J, M, rank, proj, dist, smin = one_run(c)
        print(
            f"{c:<5d} {n0:<6d} {J:<4d} {M:<2d} {rank:<4d} "
            f"{proj: .10f}   {dist: .10f}   {proj*math.sqrt(c): .8f}   {smin: .8f}"
        )


if __name__ == "__main__":
    main()
