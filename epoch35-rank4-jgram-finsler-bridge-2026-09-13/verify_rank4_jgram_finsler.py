#!/usr/bin/env python3
from __future__ import annotations
import math
from pathlib import Path
import importlib.util
import numpy as np
from scipy.optimize import minimize_scalar


def quartet_packet(c: float, u: complex, N: int):
    q = (c + u) / (c - u)
    w = c * c / (c * c - u * u)
    j = np.arange(N + 1)
    U = np.column_stack([q**j, q**(-j), np.conjugate(q)**j, np.conjugate(q)**(-j)])
    J = np.zeros((4, 4), dtype=complex)
    J[0, 3] = w
    J[3, 0] = np.conjugate(w)
    J[1, 2] = w
    J[2, 1] = np.conjugate(w)
    K = U @ J @ U.conjugate().T
    C = np.array([2.0*np.real(w*(q**n + q**(-n))) for n in range(N + 1)])
    K_direct = C[np.abs(np.arange(N+1)[:, None]-np.arange(N+1)[None, :])]
    return np.real_if_close(K), U, J, K_direct, q, w


def inertia(M, tol=1e-8):
    e = np.linalg.eigvalsh(np.asarray(M, dtype=complex))
    p = int(np.sum(e > tol))
    n = int(np.sum(e < -tol))
    return p, n, int(len(e)-p-n), e


def cluster_packet(c: float, us: list[complex], N: int):
    Us, Js, Ks = [], [], []
    for u in us:
        K, U, J, _, _, _ = quartet_packet(c, u, N)
        Us.append(U); Js.append(J); Ks.append(np.asarray(K, dtype=complex))
    Uc = np.hstack(Us)
    Jc = np.zeros((4*len(us), 4*len(us)), dtype=complex)
    for r, J in enumerate(Js):
        Jc[4*r:4*r+4, 4*r:4*r+4] = J
    return sum(Ks), Uc, Jc


def load_epoch34_module():
    here = Path(__file__).resolve().parent
    candidates = [
        here.parent/'epoch34-cone-preserving-arithmetic-stripper-2026-09-13'/'verify_cone_stripper.py',
        Path.cwd()/'epoch34-cone-preserving-arithmetic-stripper-2026-09-13'/'verify_cone_stripper.py',
    ]
    for p in candidates:
        if p.exists():
            spec = importlib.util.spec_from_file_location('epoch34', p)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            return mod
    return None


def dual_value(K, A):
    scale = max(1.0, np.linalg.norm(K, 2)/max(np.linalg.norm(A, 2), 1e-15))
    grid = np.concatenate([
        -scale*np.logspace(-6, 6, 500)[::-1],
        [0.0],
        scale*np.logspace(-6, 6, 500),
    ])
    vals = np.array([np.linalg.eigvalsh(K+l*A)[0] for l in grid])
    i = int(np.argmax(vals))
    if i == 0 or i == len(grid)-1:
        return float(grid[i]), float(vals[i])
    lo, hi = float(grid[i-1]), float(grid[i+1])
    res = minimize_scalar(
        lambda l: -np.linalg.eigvalsh(K+l*A)[0],
        bounds=(lo, hi), method='bounded', options={'xatol': 1e-11}
    )
    return float(res.x), float(-res.fun)


def target_subspaces(K, tol=1e-8):
    ek, Vk = np.linalg.eigh(K)
    rmask = np.abs(ek) > tol
    return ek, Vk, Vk[:, rmask], Vk[:, ~rmask]


def reservoir_certificate(K, A):
    ek, Vk, R, Z = target_subspaces(K)
    Az = Z.T @ A @ Z
    ez, Wz = np.linalg.eigh(Az)
    idx = int(np.argmin(ek))
    x = Vk[:, idx]
    k = float(x @ K @ x)
    ax = float(x @ A @ x)
    if ax > 0:
        iz = 0; beta = float(-ez[iz])
    elif ax < 0:
        iz = len(ez)-1; beta = float(ez[iz])
    else:
        return k, ax, float('inf'), k, 0.0, 0.0, 0.0
    v = Z @ Wz[:, iz]
    av = float(v @ A @ v)
    b = float(x @ A @ v)
    roots = np.roots([av, 2*b, ax])
    roots = [float(np.real(r)) for r in roots if abs(np.imag(r)) < 1e-7]
    t = min(roots, key=abs)
    d = (x+t*v)/math.sqrt(1+t*t)
    return (
        k, ax, beta, float(d @ K @ d), float(abs(d @ A @ d)),
        float(t*t), float(abs(ax)/beta)
    )


def angle_retention_certificate(K, A):
    """Projection-angle lower bound on the opposite-sign kernel reservoir.

    Uses the strongest negative eigenpair of A.  If y is unit with Ay=lambda y,
    delta=||P_R y||^2, and alpha_R=lambda_max(A|_R), then for z=P_Z y,

      z^* A z / ||z||^2 <= [lambda + delta(alpha_R-2lambda)]/(1-delta).

    A negative RHS gives a certified beta_- on A|_Z.  Feeding it into the
    one-vector reservoir theorem gives a certified target-retention value.
    """
    ek, Vk, R, Z = target_subspaces(K)
    ea, Va = np.linalg.eigh(A)
    lam = float(ea[0])
    y = Va[:, 0]
    delta = float(np.linalg.norm(R.T @ y)**2)
    AR = R.T @ A @ R
    alpha_R = float(np.linalg.eigvalsh(AR)[-1])
    kernel_rayleigh_upper = float((lam + delta*(alpha_R-2.0*lam))/(1.0-delta))
    beta_bound = max(0.0, -kernel_rayleigh_upper)

    idx = int(np.argmin(ek))
    x = Vk[:, idx]
    k = float(ek[idx])
    ax = float(x @ A @ x)
    if beta_bound > 0 and ax > 0:
        retained_bound = float(k/(1.0 + ax/beta_bound))
    else:
        retained_bound = float('nan')

    Az = Z.T @ A @ Z
    actual_beta = float(-np.linalg.eigvalsh(Az)[0])
    return lam, delta, alpha_R, kernel_rayleigh_upper, beta_bound, actual_beta, k, ax, retained_bound


def main():
    print('EPOCH35_RANK4_JGRAM_FINSLER_AUDIT')

    c = 20.0; u = 0.37 + 13.4j; N = 20
    K, U, J, Kd, q, w = quartet_packet(c, u, N)
    print('SINGLE_QUARTET_GENERAL_CENTER')
    print(f'c={c} u={u.real}+{u.imag}i N={N}')
    print(f'q_abs={abs(q):.15e} w_abs={abs(w):.15e}')
    print(f'factorization_max_abs_error={np.max(np.abs(K-Kd)):.3e}')
    print(f'vandermonde_rank={np.linalg.matrix_rank(U, tol=1e-10)}')
    p, n, z, _ = inertia(K)
    print(f'inertia_pos={p} inertia_neg={n} inertia_zero={z}')
    pj, nj, zj, _ = inertia(J)
    print(f'J_inertia_pos={pj} J_inertia_neg={nj} J_inertia_zero={zj}')

    us = [0.23+8.2j, 0.41+12.7j, 0.31+16.1j]
    Nc = 20
    Kc, Uc, Jc = cluster_packet(c, us, Nc)
    print('FINITE_CLUSTER')
    print(f'quartets={len(us)} N={Nc} feature_rank={np.linalg.matrix_rank(Uc, tol=1e-9)}')
    print(f'cluster_factorization_error={np.max(np.abs(Kc-Uc@Jc@Uc.conjugate().T)):.3e}')
    pc, nc, zc, _ = inertia(Kc, tol=1e-7)
    print(f'cluster_inertia_pos={pc} cluster_inertia_neg={nc} cluster_inertia_zero={zc}')

    mod = load_epoch34_module()
    if mod is not None:
        c = 20.0; a = 0.49; N = 60; X = 403
        gamma = math.sqrt(c*c-a*a); u = a + 1j*gamma
        K, U, J, _, _, _ = quartet_packet(c, u, N)
        K = np.asarray(np.real_if_close(K), dtype=float)
        Tarch = mod.arch_toeplitz(c, N)
        A, count = mod.combined_arithmetic_matrix(c, N, X, Tarch)
        print('EPOCH34_ARITHMETIC_BRIDGE')
        ea = np.linalg.eigvalsh(A)
        print(f'X={X} prime_powers={count} A_pos={np.sum(ea>1e-8)} A_neg={np.sum(ea<-1e-8)}')
        cert = reservoir_certificate(K, A)
        print('reservoir_target_eig=%.15e reservoir_A_on_target=%.15e beta_opposite=%.15e constructed_target=%.15e A_null_residual=%.3e t2=%.15e t2_bound=%.15e' % cert)

        ang = angle_retention_certificate(K, A)
        print('ANGLE_RETENTION')
        print('A_lambda_min=%.15e target_range_overlap_delta=%.15e target_range_A_max=%.15e projected_kernel_rayleigh_upper=%.15e beta_angle_bound=%.15e beta_kernel_actual=%.15e target_min_eig=%.15e A_on_target_minvec=%.15e certified_retained_target=%.15e' % ang)

        lam, val = dual_value(K, A)
        print(f'finsler_dual_lambda={lam:.15e} finsler_dual_value={val:.15e}')

        lam0 = 0.7; mu0 = -1.3
        B = lam0*A - mu0*np.eye(N+1)
        small = np.linalg.inv(J) + U.conjugate().T @ np.linalg.solve(B, U)
        lhs = inertia(B+U@J@U.conjugate().T, tol=1e-7)[:3]
        ib = inertia(B, tol=1e-7)[:3]
        ismall = inertia(small, tol=1e-7)[:3]
        ij = inertia(np.linalg.inv(J), tol=1e-7)[:3]
        rhs = (
            ib[0] + ismall[1] - ij[1],
            ib[1] + ismall[0] - ij[0],
            ib[2] + ismall[2] - ij[2],
        )
        print(f'haynsworth_full_inertia={lhs} haynsworth_reduced_inertia={rhs}')
    else:
        print('EPOCH34_ARITHMETIC_BRIDGE=SKIPPED sibling verifier not found')

    print('STATUS=EXACT_PACKET_THEOREMS_PLUS_DETERMINISTIC_NUMERICAL_AUDIT_RH_OPEN')


if __name__ == '__main__':
    main()
