#!/usr/bin/env python3
"""Deterministic high-precision reconnaissance for Epoch 43.

This is numerical evidence, not an exact-rational certificate.  It evaluates the
same positive theta kernel used by the repository and forms the Maclaurin
coefficients of

    G(y) = 2 F'(y)/F(y),
    F(y) = xi(1/2 + sqrt(y))/xi(1/2).

Under RH, G is Stieltjes and therefore G(y)=sum (-1)^n mu_n y^n with a
Stieltjes moment sequence mu_n.  The script prints the first derivative signs
and Hankel determinants.
"""

from mpmath import mp

mp.dps = 60


def Phi(u):
    s = mp.mpf("0")
    # At u>=0 the theta-series tail after n=23 is utterly negligible at the
    # displayed precision; this is a numerical verifier, not the rational
    # certificate engine.
    for n in range(1, 24):
        nn = mp.mpf(n)
        s += (
            2 * mp.pi**2 * nn**4 * mp.e**(9*u)
            - 3 * mp.pi * nn**2 * mp.e**(5*u)
        ) * mp.e**(-mp.pi * nn**2 * mp.e**(4*u))
    return s


def main():
    moments = []
    for k in range(7):
        moments.append(
            mp.quad(lambda u, k=k: u**(2*k) * Phi(u), [0, 1, 2, 4, 8])
        )

    # F(y)=sum a_k y^k, normalized to a_0=1.
    a = [moments[k] / mp.factorial(2*k) / moments[0] for k in range(len(moments))]

    # Solve F*G=2F' coefficientwise.
    g = []
    for n in range(len(a)-1):
        rhs = 2 * (n+1) * a[n+1]
        for k in range(1, n+1):
            rhs -= a[k] * g[n-k]
        g.append(rhs)

    deriv = [mp.factorial(n) * g[n] for n in range(len(g))]
    mu = [(-1)**n * g[n] for n in range(len(g))]

    print("EPOCH43_STIELTJES_THETA_NUMERICAL_AUDIT")
    for k, val in enumerate(moments):
        print(f"m_{2*k}={mp.nstr(val, 30)}")
    for n, val in enumerate(deriv):
        print(f"G_derivative_{n}_at_0={mp.nstr(val, 30)}")
    for n, val in enumerate(mu):
        print(f"mu_{n}={mp.nstr(val, 30)}")

    for r in (1, 2):
        H = mp.matrix([[mu[i+j] for j in range(r+1)] for i in range(r+1)])
        print(f"hankel_unshifted_det_order_{r+1}={mp.nstr(mp.det(H), 30)}")

    for r in (1, 2):
        H = mp.matrix([[mu[i+j+1] for j in range(r+1)] for i in range(r+1)])
        print(f"hankel_shifted_det_order_{r+1}={mp.nstr(mp.det(H), 30)}")

    alternating = all(((-1)**n) * deriv[n] > 0 for n in range(len(deriv)))
    print(f"alternating_derivatives_through_order_5={int(alternating)}")
    print("STATUS=NUMERICAL_EVIDENCE_ONLY_FIRST_DERIVATIVE_SIGN_ALREADY_RATIONAL_CERTIFIED_ELSEWHERE")


if __name__ == "__main__":
    main()
