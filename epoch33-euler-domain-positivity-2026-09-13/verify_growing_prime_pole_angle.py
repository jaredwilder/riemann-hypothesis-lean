#!/usr/bin/env python3
"""Growing-sector numerical receipt for the prime-span/pole-angle program.

Evidence only.  The exact reduction is in
CHRISTOFFEL-DARBOUX-PRIME-GRAM-REDUCTION.md.
"""

import math
import numpy as np
import mpmath as mp

mp.mp.dps = 80

A = 0.4
SIGMA = 0.25
C_VALUES = [400, 800, 1200, 1600, 2400]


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
    maxn = n0 + J
    seq = [mp.mpf(1)]
    if maxn >= 1:
        seq.append(-mp.mpf(x))
    for n in range(1, maxn):
        nxt = ((2 * n - mp.mpf(x)) * seq[-1] - (n - 1) * seq[-2]) / (n + 1)
        seq.append(nxt)
    vals = [((-1) ** (n0 + j)) * seq[n0 + j] for j in range(J + 1)]
    norm = mp.sqrt(mp.fsum(v * v for v in vals))
    return np.array([float(v / norm) for v in vals], dtype=float)


def one_run(c):
    tau = 0.8 * math.log(math.log(c))
    Q = 2 * (tau + SIGMA) + 0.2
    X = math.exp(Q)
    n0 = int(round(tau * c))
    J = int(round(SIGMA * c))
    nodes = prime_powers_upto(X)

    rows = []
    for m in nodes:
        rows.append(laguerre_minus1_block(2 * c * math.log(m), n0, J))
    V = np.vstack(rows)

    _, svals, vh = np.linalg.svd(V, full_matrices=False)
    rank = int(np.sum(svals > 1e-10 * svals[0]))
    B = vh[:rank, :]

    gamma = math.sqrt(c * c - A * A)
    u = A + 1j * gamma
    q = (c + u) / (c - u)
    p = q ** np.arange(J + 1)
    p /= np.linalg.norm(p)

    proj = B.conj().T @ (B @ p)
    return tau, Q, X, len(nodes), rank, float(np.linalg.norm(proj)), float(np.linalg.norm(p-proj)), float(svals[rank-1])


def main():
    print(f"a={A} sigma={SIGMA}; tau(c)=0.8 log log c; Q(c)=2(tau+sigma)+0.2")
    print("c      tau       X         M rank   projection       distance         row-smin")
    for c in C_VALUES:
        tau, Q, X, M, rank, proj, dist, smin = one_run(c)
        print(f"{c:<5d} {tau: .6f} {X: .6f} {M:<2d} {rank:<4d} {proj: .10f}   {dist: .10f}   {smin: .8f}")


if __name__ == "__main__":
    main()
