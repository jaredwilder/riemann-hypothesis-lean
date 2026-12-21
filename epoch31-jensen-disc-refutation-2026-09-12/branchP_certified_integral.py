"""
branch P, round seventy one -- THE CAMPAIGN'S FIRST CERTIFIED NUMBER.

The enclosure of round fifty six bounds the INTEGRAND. The decision theorems take a bound on an
INTEGRAL. This file closes that one step for the easiest piece of the reader -- the right-edge
term, where the abscissa is far from the strip and the expansion converges fast -- by a crude
rectangle enclosure over uniform panels:

    int_0^T f  in  sum_panels [ width * enclosure of f over the panel ]

Every quantity below is outward-rounded. The result is an enclosure, not a float, and the
non-rigorous value is printed beside it ONLY as a containment check.
"""
import mpmath as mp
from mpmath import iv, bernfrac

def enclosure(S, N=30, M=12):
    total = iv.mpc(iv.mpf([0, 0]), iv.mpf([0, 0]))
    for n in range(1, N):
        total += iv.mpf([n, n]) ** (-S)
    total += (iv.mpf([N, N]) ** (-S)) / iv.mpf([2, 2])
    total += (iv.mpf([N, N]) ** (iv.mpf([1, 1]) - S)) / (S - iv.mpf([1, 1]))
    term = None
    for k in range(1, M + 2):
        rising = iv.mpc(iv.mpf([1, 1]), iv.mpf([0, 0]))
        for j in range(0, 2 * k - 1):
            rising = rising * (S + iv.mpf([j, j]))
        p, q = bernfrac(2 * k)
        f = mp.factorial(2 * k)
        term = (iv.mpf([p, p]) / iv.mpf([q, q])) / iv.mpf([f, f]) * rising * (
            iv.mpf([N, N]) ** (-S - iv.mpf([2 * k - 1, 2 * k - 1])))
        if k <= M:
            total += term
    sig_lo = S.real.a
    pref = abs(S + iv.mpf([2 * M + 1, 2 * M + 1])) / iv.mpf(
        [sig_lo + 2 * M + 1, sig_lo + 2 * M + 1])
    return total, pref * abs(term)

def certified_log_abs_integral(b, T, K):
    """enclosure of int_0^T log|zeta(b+it)| dt by the rectangle rule over K uniform panels."""
    w = mp.mpf(T) / K
    acc = iv.mpf([0, 0])
    for i in range(K):
        t0, t1 = w * i, w * (i + 1)
        S = iv.mpc(iv.mpf([b, b]), iv.mpf([t0, t1]))
        val, bnd = enclosure(S)
        # |zeta| enclosed, then its logarithm; the remainder widens the enclosure first
        lo = abs(val) - bnd
        hi = abs(val) + bnd
        if lo.a <= 0:
            return None, i          # the enclosure straddles zero; log is unbounded
        z = iv.mpf([lo.a, hi.b])
        acc += iv.log(z) * iv.mpf([w, w])
    return acc, None

def main():
    print(__doc__)
    b = 2.0
    print(f"{'T':>6} {'panels':>7} {'certified enclosure':>44} {'width':>12} {'contains quad?':>15}")
    for T, K in ((5.0, 50), (5.0, 200), (10.0, 100), (10.0, 400)):
        acc, fail = certified_log_abs_integral(b, T, K)
        if acc is None:
            print(f"{T:6.1f} {K:7d} {'STRADDLES ZERO at panel ' + str(fail):>44}")
            continue
        ref = mp.quad(lambda t: mp.log(abs(mp.zeta(mp.mpc(b, t)))), [0, T])
        inside = (acc.a <= ref <= acc.b)
        lo_s = mp.nstr(mp.mpf(acc.a), 12)
        hi_s = mp.nstr(mp.mpf(acc.b), 12)
        wid = mp.nstr(mp.mpf(acc.b) - mp.mpf(acc.a), 4)
        print(f"{T:6.1f} {K:7d} [{lo_s}, {hi_s}]".ljust(60)
              + f" {wid:>12} {('YES' if inside else 'NO'):>15}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18): the enclosure WIDTH, and whether the")
    print("non-rigorous value lies inside it.")
    print()
    print("  FALSIFIER  MEASURE containment and width.")
    print("             DEAD IF the non-rigorous value falls outside a certified enclosure,")
    print("             or if the width does not fall as panels are added.")

if __name__ == "__main__":
    main()
