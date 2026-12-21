#!/usr/bin/env python3
from __future__ import annotations
import numpy as np


def packet(c: float, u: complex, N: int):
    q = (c + u) / (c - u)
    w = c*c / (c*c - u*u)
    j = np.arange(N+1)
    U = np.column_stack([q**j, q**(-j), np.conjugate(q)**j, np.conjugate(q)**(-j)])
    J = np.zeros((4, 4), dtype=complex)
    J[0, 3] = w
    J[3, 0] = np.conjugate(w)
    J[1, 2] = w
    J[2, 1] = np.conjugate(w)
    K = U @ J @ U.conjugate().T
    return K, U, J, q


def feature_derivative(c: float, u: complex, h: complex, N: int):
    _, U, J, q = packet(c, u, N)
    qp = 2*c*h/(c-u)**2
    qb = np.conjugate(q)
    qbp = np.conjugate(qp)
    Ud = np.zeros_like(U)
    for j in range(1, N+1):
        Ud[j, 0] = j*q**(j-1)*qp
        Ud[j, 1] = -j*q**(-j-1)*qp
        Ud[j, 2] = j*qb**(j-1)*qbp
        Ud[j, 3] = -j*qb**(-j-1)*qbp
    return Ud


def range_kernel(K, tol=1e-9):
    e, V = np.linalg.eigh(K)
    R = V[:, np.abs(e) > tol]
    Z = V[:, np.abs(e) <= tol]
    return R, Z


def four_small_nonzero_eigs(H):
    e = np.linalg.eigvalsh(H)
    idx8 = np.argsort(np.abs(e))[-8:]
    e8 = e[idx8]
    small = e8[np.argsort(np.abs(e8))[:4]]
    return np.sort(small)


def hierarchy_bands(H, m: int):
    e = np.linalg.eigvalsh(H)
    nz = e[np.argsort(np.abs(e))[-4*m:]]
    ordered = nz[np.argsort(np.abs(nz))[::-1]]
    return [ordered[4*k:4*k+4] for k in range(m)]


def main():
    c = 20.0
    u0 = 0.3 + 10.0j
    h = 1.0 + 0.0j
    N = 20

    K0, U0, J0, q0 = packet(c, u0, N)
    Ud = feature_derivative(c, u0, h, N)
    R, Z = range_kernel(K0)

    confluent = Z.conjugate().T @ Ud @ J0 @ Ud.conjugate().T @ Z
    nu = np.linalg.eigvalsh(confluent)
    nu = nu[np.abs(nu) > 1e-9]
    predicted = nu/2.0

    dh = 3e-4
    Kp, _, _, _ = packet(c, u0 + dh*h, N)
    Km, _, _, _ = packet(c, u0 - dh*h, N)
    K1_fd = (Kp-Km)/(2*dh)
    K2_fd = (Kp-2*K0+Km)/(dh*dh)
    first_kernel = Z.conjugate().T @ K1_fd @ Z
    second_kernel = 0.5*(Z.conjugate().T @ K2_fd @ Z)

    print('EPOCH36_CONFLUENT_QUARTET_AUDIT')
    print('TWO_QUARTET_QUADRATIC_BIRTH')
    print(f'c={c} u0={u0.real}+{u0.imag}i h={h.real}+{h.imag}i N={N}')
    print(f'base_feature_rank={np.linalg.matrix_rank(U0, tol=1e-10)}')
    print(f'confluent_feature_rank={np.linalg.matrix_rank(np.hstack([U0, Ud]), tol=1e-9)}')
    print(f'first_order_kernel_norm={np.linalg.norm(first_kernel, 2):.3e}')
    print(f'second_derivative_identity_error={np.linalg.norm(second_kernel-confluent, 2):.3e}')
    print('confluent_nonzero_eigs=' + ','.join(f'{x:.15e}' for x in nu))
    print('predicted_small_eig_coeffs=' + ','.join(f'{x:.15e}' for x in predicted))
    print(f'confluent_inertia_pos={np.sum(nu>0)} confluent_inertia_neg={np.sum(nu<0)}')

    for eps in [0.02, 0.01, 0.005, 0.003]:
        Ke, _, _, _ = packet(c, u0 + eps*h, N)
        small = four_small_nonzero_eigs(K0+Ke)
        scaled = small/(eps*eps)
        rel = np.max(np.abs((scaled-predicted)/np.maximum(np.abs(predicted), 1e-30)))
        print(
            f'eps={eps:.6g} scaled_small=' + ','.join(f'{x:.15e}' for x in scaled)
            + f' max_relative_error_to_half_confluent={rel:.6e}'
        )

    dlogq = 2*c*h/(c*c-u0*u0)
    print(f'dlogq_abs={abs(dlogq):.15e}')
    print(f'natural_block_separation_factor_N_dlogq={N*abs(dlogq):.15e}')

    print('THREE_QUARTET_EVEN_POWER_HIERARCHY')
    c3 = 2.0
    u3 = 0.3 + 1.0j
    N3 = 12
    xis = [-1.0, 0.0, 1.0]
    for eps in [0.1, 0.05, 0.03]:
        H = sum(packet(c3, u3 + eps*xi, N3)[0] for xi in xis)
        bands = hierarchy_bands(H, 3)
        pieces = []
        for k, band in enumerate(bands):
            scaled = np.sort(band/(eps**(2*k)))
            pieces.append(
                f'band{k}_scaled=' + ','.join(f'{x:.15e}' for x in scaled)
                + f' signs=({np.sum(band>0)}+,{np.sum(band<0)}-)'
            )
        print(f'eps={eps:.6g} ' + ' '.join(pieces))

    print('STATUS=EXACT_CONFLUENT_HIERARCHY_WITH_NUMERICAL_HOSTILE_CHECK_RH_OPEN')


if __name__ == '__main__':
    main()
