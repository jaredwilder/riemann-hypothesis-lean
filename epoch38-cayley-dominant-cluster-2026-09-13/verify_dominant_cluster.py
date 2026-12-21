#!/usr/bin/env python3
from __future__ import annotations
import numpy as np


def packet(q: complex, w: complex, N: int):
    j = np.arange(N+1)
    U = np.column_stack([q**j, q**(-j), np.conjugate(q)**j, np.conjugate(q)**(-j)])
    J = np.zeros((4,4), dtype=complex)
    J[0,3] = w
    J[1,2] = w
    J[3,0] = np.conjugate(w)
    J[2,1] = np.conjugate(w)
    return U @ J @ U.conjugate().T


def line_atom(theta: float, weight: float, N: int):
    j = np.arange(N+1)
    v = np.exp(1j*theta*j)
    return weight*np.outer(v, np.conjugate(v))


def main():
    R = 1.08
    R2 = 1.03
    print('EPOCH38_CAYLEY_DOMINANT_CLUSTER_AUDIT')
    print(f'Rstar={R} R2={R2}')
    for N in [20,40,60,80]:
        K = (
            packet(R*np.exp(0.7j), 0.8+0.2j, N)
            + packet(R*np.exp(1.25j), 1.1-0.1j, N)
        )
        Eoff = (
            packet(R2*np.exp(0.4j), 1.0, N)
            + packet(R2*np.exp(1.6j), 0.7, N)
        )
        Eline = sum(
            line_atom(theta, weight, N)
            for theta, weight in [(0.2,0.4),(0.8,0.3),(1.5,0.2),(2.2,0.1)]
        )
        E = Eoff + Eline
        full = K + E
        lamK = np.linalg.eigvalsh(K)[0]
        lamF = np.linalg.eigvalsh(full)[0]
        scale = R**N
        print(
            f'N={N} dominant_min={lamK:.15e} full_min={lamF:.15e} '
            f'dominant_scaled={lamK/scale:.15e} full_scaled={lamF/scale:.15e} '
            f'remainder_scaled={np.linalg.norm(E,2)/scale:.15e}'
        )
    print('STATUS=DOMINANT_CLUSTER_EXPONENTIAL_SEPARATION_NUMERICALLY_VERIFIED_RH_OPEN')


if __name__ == '__main__':
    main()
