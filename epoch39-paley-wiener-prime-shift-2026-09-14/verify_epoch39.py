#!/usr/bin/env python3
"""
Epoch 39 deterministic audit:
- disk/half-plane Laguerre basis map;
- quartet Toeplitz form = 2 Re(F(u/c) F(-u/c));
- one-lobe and two-lobe finite-Laguerre concentration examples.

Evidence/calibration only. Exact identities are proved in README.md.
"""
import math
import numpy as np
from scipy.special import roots_legendre


def laguerre_phi_matrix(ts, N):
    ts = np.asarray(ts, dtype=float)
    out = np.empty((len(ts), N + 1), float)
    base = np.sqrt(2.0) * np.exp(-ts)
    out[:, 0] = base
    if N >= 1:
        out[:, 1] = base * (1.0 - 2.0 * ts)
    for n in range(1, N):
        out[:, n + 1] = ((2 * n + 1 - 2 * ts) * out[:, n] - n * out[:, n - 1]) / (n + 1)
    return out


def concentration_matrix(N, a, b, qorder=500):
    x, w = roots_legendre(qorder)
    ts = (a + b) / 2 + (b - a) * x / 2
    ww = (b - a) * w / 2
    Phi = laguerre_phi_matrix(ts, N)
    C = Phi.T @ (ww[:, None] * Phi)
    return (C + C.T) / 2


def concentration_union(N, intervals, qorder=300):
    C = np.zeros((N + 1, N + 1))
    for a, b in intervals:
        C += concentration_matrix(N, a, b, qorder)
    return (C + C.T) / 2


def toeplitz_real_from_b(b):
    N = len(b) - 1
    T = np.zeros((N + 1, N + 1), float)
    T[np.diag_indices(N + 1)] = float(np.real(b[0]))
    for n in range(1, N + 1):
        v = float(np.real(b[n])) / 2.0
        idx = np.arange(N + 1 - n)
        T[idx, idx + n] = v
        T[idx + n, idx] = v
    return T


def quartet_H_coeffs_opt(c, a, N):
    gamma = math.sqrt(c * c - a * a)
    eta = a / gamma
    chi = 1j * eta
    w = 1 + 1j * eta
    Tn = np.empty(N + 1, complex)
    Tn[0] = 1
    if N >= 1:
        Tn[1] = chi
    for n in range(1, N):
        Tn[n + 1] = 2 * chi * Tn[n] - Tn[n - 1]
    C = 2 * np.real(w * Tn)
    b = C.copy()
    if N >= 1:
        b[1:] *= 2
    return b


def D_eval(d, z):
    return sum(d[n] * z**n for n in range(len(d)))


def F_eval(d, s):
    z = (1 - s) / (1 + s)
    return math.sqrt(2.0) / (1 + s) * D_eval(d, z)


def quartet_identity_error(c, a, N, seed=2):
    rng = np.random.default_rng(seed)
    d = rng.normal(size=N + 1)
    d /= np.linalg.norm(d)
    T = toeplitz_real_from_b(quartet_H_coeffs_opt(c, a, N))
    gamma = math.sqrt(c * c - a * a)
    u = a + 1j * gamma
    lhs = float(d @ T @ d)
    rhs = float(2 * np.real(F_eval(d, u / c) * F_eval(d, -u / c)))
    return lhs, rhs, abs(lhs - rhs)


def single_interval(c, N, a, T0, W, threshold=0.99):
    C = concentration_matrix(N, T0, T0 + W)
    vals, V = np.linalg.eigh(C)
    idx = vals > threshold
    sign = np.array([(-1) ** n for n in range(N + 1)])
    D = sign[:, None] * V[:, idx]
    Tt = toeplitz_real_from_b(quartet_H_coeffs_opt(c, a, N))
    Rt = D.T @ Tt @ D
    Rt = (Rt + Rt.T) / 2
    return int(idx.sum()), float(vals[idx].min()), float(np.linalg.eigvalsh(Rt)[0])


def two_interval(c, N, a, Mgap, Afrac=0.15, wfrac=0.18, threshold=0.8):
    lo = c * math.log(Mgap)
    hi = c * math.log(Mgap + 1)
    sep = (lo + hi) / 2
    gap = hi - lo
    width = wfrac * gap
    A = Afrac * N
    intervals = [(A, A + width), (A + sep, A + sep + width)]
    C = concentration_union(N, intervals)
    vals, V = np.linalg.eigh(C)
    idx = vals > threshold
    if not np.any(idx):
        return sep / c, gap, width, 0, float(vals[-1]), float("nan")
    sign = np.array([(-1) ** n for n in range(N + 1)])
    D = sign[:, None] * V[:, idx]
    Tt = toeplitz_real_from_b(quartet_H_coeffs_opt(c, a, N))
    Rt = D.T @ Tt @ D
    Rt = (Rt + Rt.T) / 2
    return sep / c, gap, width, int(idx.sum()), float(vals[-1]), float(np.linalg.eigvalsh(Rt)[0])


def main():
    print("EPOCH39_PALEY_WIENER_AUDIT")
    lhs, rhs, err = quartet_identity_error(20.0, 0.49, 10)
    print("QUARTET_IDENTITY")
    print(f"lhs={lhs:.15e}")
    print(f"rhs={rhs:.15e}")
    print(f"abs_error={err:.3e}")

    print("ONE_INTERVAL")
    for c in (20, 40, 80):
        N = 3 * c
        k, conc, tmin = single_interval(c, N, 0.49, 0.4 * N, 0.6 * c, 0.99)
        print(f"c={c} N={N} dim99={k} min_conc={conc:.15e} target_min={tmin:.15e}")

    print("TWO_INTERVAL")
    for c in (40, 80):
        N = 3 * c
        for M in (2, 3, 4, 5):
            sep, gap, width, dim, maxconc, tmin = two_interval(c, N, 0.49, M)
            print(
                f"c={c} N={N} M={M} sep_over_c={sep:.12g} gap={gap:.12g} "
                f"width={width:.12g} dim80={dim} max_conc={maxconc:.15e} target_min={tmin:.15e}"
            )


if __name__ == "__main__":
    main()
