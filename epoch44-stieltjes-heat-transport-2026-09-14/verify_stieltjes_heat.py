#!/usr/bin/env python3
"""Exact-rational coefficient audit for Epoch 44.

Checks that

    G_t = 6 G_y + 4 y G_yy + 2 G^2 + 4 y G G_y

with G=sum (-1)^n mu_n y^n implies

    dot(mu_n)=2(n+1)[sum_{k=0}^n mu_k mu_{n-k}-(2n+3)mu_{n+1}].

This is an algebraic verifier, not a zeta/RH computation.
"""
from fractions import Fraction as F

MU = [F(3,2), F(2,5), F(7,20), F(1,8), F(3,50), F(1,33), F(2,105)]
G = [((-1) ** n) * MU[n] for n in range(len(MU))]


def pde_rhs_coeff(n):
    # 6 G_y
    v = 6 * (n + 1) * G[n + 1]

    # 4 y G_yy
    if n >= 1:
        v += 4 * n * (n + 1) * G[n + 1]

    # 2 G^2
    v += 2 * sum(G[k] * G[n-k] for k in range(n + 1))

    # 4 y G G_y
    if n >= 1:
        v += 4 * sum(G[k] * (n-k) * G[n-k] for k in range(n))

    return v


def closed_mu_dot(n):
    conv = sum(MU[k] * MU[n-k] for k in range(n + 1))
    return 2 * (n + 1) * (conv - (2*n + 3) * MU[n + 1])


def main():
    print("EPOCH44_STIELTJES_HEAT_TRANSPORT_EXACT_AUDIT")
    ok = True
    for n in range(5):
        direct_gdot = pde_rhs_coeff(n)
        closed_mudot = closed_mu_dot(n)
        converted_gdot = ((-1) ** n) * closed_mudot
        same = direct_gdot == converted_gdot
        ok = ok and same
        print(
            f"n={n} direct_gdot={direct_gdot} "
            f"closed_mudot={closed_mudot} "
            f"converted_gdot={converted_gdot} agree={int(same)}"
        )
    print(f"ALL_EXACT={int(ok)}")
    print("STATUS=PASS_EXACT_RATIONAL_COEFFICIENT_IDENTITY" if ok else "STATUS=FAIL")


if __name__ == "__main__":
    main()
