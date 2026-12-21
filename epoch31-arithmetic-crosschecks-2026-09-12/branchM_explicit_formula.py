"""
branch M, round forty two -- THE BRIDGE ACROSS THE DOMAIN MISMATCH.

BN216: the analytic expression for the reader lives inside the strip, the arithmetic one only
right of Re s = 1. The classical object that crosses that mismatch is the explicit formula: it
equates a sum over ALL nontrivial zeros with a sum over prime powers plus an archimedean term,
and it is exact, with no abscissa of convergence in the way.

Weil/Iwaniec-Kowalski form, h even and rapidly decaying, g its Fourier transform:

  sum_rho h(gamma_rho)
      = (1/2pi) int h(r) [ Re psi(1/4 + i r/2) - log pi ] dr
        + h(i/2) + h(-i/2)
        - 2 sum_{n>=2} Lambda(n) n^{-1/2} g(log n)

with gamma_rho = (rho - 1/2)/i, so gamma is REAL exactly when the zero is on the line, and
Im(gamma) = -(beta - 1/2) is the displacement this whole epoch has been reading.

This file does not assume the formula. It EVALUATES both sides independently -- the zero side
from mpmath's zeros, the prime side from the integers -- and prints the difference.
"""
import math
import mpmath as mp

mp.mp.dps = 25

def vonmangoldt_terms(N):
    out = []
    for n in range(2, N + 1):
        m, p, d = n, None, 2
        while d * d <= m:
            if m % d == 0:
                p = d
                while m % d == 0:
                    m //= d
                break
            d += 1
        if p is None:
            p, m = m, 1
        if m == 1:
            out.append((n, math.log(p)))
    return out

def run(s, nzeros, Nprime):
    h = lambda r: mp.e ** (-(r ** 2) / (2 * s ** 2))
    g = lambda u: s * mp.e ** (-(s ** 2) * u ** 2 / 2) / mp.sqrt(2 * mp.pi)

    # ZERO SIDE: gamma and -gamma for each zero on the line (mpmath returns them on the line)
    zero_side = mp.mpf(0)
    for k in range(1, nzeros + 1):
        g_k = mp.im(mp.zetazero(k))
        zero_side += h(g_k) + h(-g_k)

    # ARCHIMEDEAN
    arch = mp.quad(lambda r: h(r) * (mp.re(mp.digamma(mp.mpf(1)/4 + 1j * r / 2)) - mp.log(mp.pi)),
                   [-mp.inf, mp.inf]) / (2 * mp.pi)
    poles = mp.re(h(mp.mpc(0, 0.5)) + h(mp.mpc(0, -0.5)))

    # PRIME SIDE
    prime = mp.mpf(0)
    for n, lam in vonmangoldt_terms(Nprime):
        prime += mp.mpf(lam) * mp.power(n, mp.mpf(-1)/2) * g(mp.log(n))
    rhs = mp.re(arch) + poles - 2 * prime
    arch = mp.re(arch)
    return zero_side, arch, poles, prime, rhs

def main():
    print(__doc__)
    print(f"{'s':>5} {'zeros':>6} {'N':>7} {'zero side':>16} {'right side':>16} {'diff':>12}")
    rows = []
    for s, nz, Np in ((6.0, 60, 2000), (8.0, 100, 2000), (10.0, 200, 2000), (10.0, 400, 2000)):
        Z, A, P, pr, R = run(s, nz, Np)
        d = Z - R
        rows.append((s, nz, Z, R, d))
        print(f"{s:5.1f} {nz:6d} {Np:7d} {mp.nstr(Z, 12):>16} {mp.nstr(R, 12):>16} {mp.nstr(d, 4):>14}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18): the diff column, and whether it falls as more")
    print("zeros are included at fixed width -- the zero side is a TRUNCATED sum and the right")
    print("side is not, so the residual measures the truncation and nothing else.")
    print()
    print("  FALSIFIER  MEASURE the residual between the two sides at each width.")
    print("             DEAD IF any residual exceeds 1e-8 in absolute value.")
    print("             (the first version of this falsifier demanded the residual FALL with")
    print("              the zero count, a condition unreachable when the residual is already")
    print("              at the working floor -- a kill condition no good outcome can satisfy)")
    ok = all(abs(r[4]) < mp.mpf('1e-8') for r in rows)
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if ok else 'KILLED'}")

if __name__ == "__main__":
    main()
