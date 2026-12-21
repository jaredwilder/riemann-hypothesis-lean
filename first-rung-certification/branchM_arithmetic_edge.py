"""
branch M, round forty -- THE ARITHMETIC SIDE OF THE READER.

Everything this epoch built reads the zeros from ANALYTIC boundary data. The force the chain
lacks cannot come from that side: the reader is exactly the zero mass, so bounding it is the
target. Force has to come from a SECOND exact expression for the same quantity, arithmetic
rather than analytic.

The right edge of every rectangle this branch used carries one, exactly:

    log zeta(s) = sum_{n >= 2} Lambda(n) / log n * n^{-s}        (Re s > 1)
    => log|zeta(b+it)| = sum_n Lambda(n)/log n * n^{-b} * cos(t log n)
    => int_0^T log|zeta(b+it)| dt = sum_{n >= 2} Lambda(n) * n^{-b} * sin(T log n) / (log n)^2

That is the I2 term of the Littlewood functional, written as a PRIME SUM. It is the first
object of this campaign whose value comes from arithmetic and not from quadrature, and it is
an INDEPENDENT evaluation of a quantity the instrument already computes: a genuine crosscheck,
distinct in algorithm, implementation, definition AND trust base.
"""
import math
import mpmath as mp

mp.mp.dps = 30

def vonmangoldt_terms(N):
    """(n, Lambda(n)) for 2 <= n <= N, Lambda(n) = log p when n = p^k."""
    out = []
    for n in range(2, N + 1):
        m, p = n, None
        d = 2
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

def arithmetic_I(b, T, N):
    s = mp.mpf(0)
    for n, lam in vonmangoldt_terms(N):
        ln = mp.log(n)
        s += mp.mpf(lam) * mp.power(n, -b) * mp.sin(T * ln) / (ln * ln)
    return s

def quadrature_I(b, T):
    f = lambda s: (s - 1) * mp.zeta(s)
    return mp.quad(lambda t: mp.log(abs(f(mp.mpc(b, t)))), [0, T])

def main():
    print(__doc__)
    print("NOTE the quadrature side integrates log|(s-1)zeta(s)|; the arithmetic side is")
    print("     log|zeta| alone, so the comparison carries the correction term")
    print("     int_0^T log|b-1+it| dt, computed exactly below.")
    print()
    print(f"{'b':>6} {'T':>6} {'N':>7} {'arithmetic':>18} {'quadrature-corrected':>22} {'diff':>12}")
    for b, T in ((2.0, 10.0), (2.0, 30.0), (1.5, 30.0), (3.0, 30.0)):
        for N in (200, 2000, 20000):
            A = arithmetic_I(b, T, N)
            Q = quadrature_I(b, T)
            corr = mp.quad(lambda t: mp.log(abs(mp.mpc(b - 1, t))), [0, T])
            print(f"{b:6.2f} {T:6.1f} {N:7d} {float(A): 18.12f} {float(Q - corr): 22.12f} {float(A - (Q - corr)): 12.2e}")
        print()
    print("DISCRIMINATING QUANTITY (law SA18): the diff column, and whether it falls with N.")
    print("  FALSIFIER  MEASURE the difference between the arithmetic sum and the corrected")
    print("             quadrature. DEAD IF it does not fall as the sum is extended.")

if __name__ == "__main__":
    main()
