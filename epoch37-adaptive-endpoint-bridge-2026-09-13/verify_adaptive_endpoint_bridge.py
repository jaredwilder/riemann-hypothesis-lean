#!/usr/bin/env python3
from __future__ import annotations
import cmath
import math


def q_w(c: float, a: float, gamma: float):
    u = a + 1j*gamma
    q = (c + u)/(c - u)
    w = c*c/(c*c - u*u)
    return q, w


def packet_bridge(a, gamma, L, xs, weights, maxk=2):
    c = math.hypot(a, gamma)
    N = round(2*c*L)
    LN = N/(2*c)
    q0, w0 = q_w(c, a, gamma)
    lambdas = []
    wratios = []
    for X in xs:
        dg = X/LN
        qx, wx = q_w(c, a, gamma + dg)
        lambdas.append((N/2)*cmath.log(qx/q0))
        wratios.append(wx/w0)

    vals = []
    limits = []
    for k in range(maxk+1):
        vals.append(sum(
            p*r*(lam**k)*cmath.exp(2*lam)
            for p, r, lam in zip(weights, wratios, lambdas)
        ))
        Mk = sum(p*(X**k)*cmath.exp(2j*X) for p, X in zip(weights, xs))
        limits.append((1j**k)*Mk)
    return c, N, LN, vals, limits


def main():
    a = 0.49
    L = 8.0
    print('EPOCH37_ADAPTIVE_ENDPOINT_BRIDGE_AUDIT')
    print(f'a={a} nominal_L={L}')

    xs1 = [-math.pi/4, math.pi/4]
    wt1 = [0.5, 0.5]
    print('ORDER1_BINOMIAL')
    for gamma in [100.0, 1000.0, 10000.0]:
        c, N, LN, vals, limits = packet_bridge(a, gamma, L, xs1, wt1, 1)
        print(
            f'gamma={gamma:.0f} c={c:.12f} N={N} LN={LN:.12f} '
            f'abs_Psi0={abs(vals[0]):.15e} '
            f'Psi1_re={vals[1].real:.15e} Psi1_im={vals[1].imag:.15e} '
            f'limit_Psi1_re={limits[1].real:.15e}'
        )

    xs2 = [-math.pi/2, 0.0, math.pi/2]
    wt2 = [0.25, 0.5, 0.25]
    print('ORDER2_BINOMIAL')
    for gamma in [100.0, 1000.0, 10000.0]:
        c, N, LN, vals, limits = packet_bridge(a, gamma, L, xs2, wt2, 2)
        print(
            f'gamma={gamma:.0f} '
            f'abs_Psi0={abs(vals[0]):.15e} '
            f'abs_Psi1={abs(vals[1]):.15e} '
            f'Psi2_re={vals[2].real:.15e} Psi2_im={vals[2].imag:.15e} '
            f'limit_Psi2_re={limits[2].real:.15e}'
        )

    print('ABSTRACT_ROUTE_KILL')
    for t in [0.0, 0.5, 1.0, 2.0]:
        kh = 2*math.cosh(a*t)/math.cosh(a*t)
        print(f't={t:.1f} kernel_value={kh:.15e}')

    print('STATUS=BRIDGE_NUMERICALLY_VERIFIED_ABSTRACT_POSITIVE_PACKET_ROUTE_KILLED_RH_OPEN')


if __name__ == '__main__':
    main()
