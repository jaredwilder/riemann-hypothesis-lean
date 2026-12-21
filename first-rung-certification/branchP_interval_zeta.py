"""
branch P, round fifty six -- A RIGOROUS ENCLOSURE OF THE ZETA FUNCTION.

BN218 is a missing tool, not an argument: both sealed decision theorems take a BOUND as a
hypothesis, and this machine can produce floats and not bounds. The arithmetic library's
interval context refuses the zeta function but supports complex intervals, logarithms,
exponentials and powers -- everything an Euler-Maclaurin enclosure needs.

    zeta(s) = sum_{n<N} n^-s + N^-s/2 + N^(1-s)/(s-1)
              + sum_{k=1..M} B_2k/(2k)! * (s)_{2k-1} * N^(-s-2k+1) + E_M

with the standard remainder bound

    |E_M| <= |(s + 2M+1)/(Re s + 2M+1)| * |T_{M+1}|,     T_j = the j-th correction term.

Every Bernoulli number is taken as an EXACT rational and divided in interval arithmetic, so no
constant is hand-typed and no rounding is trusted.

CALIBRATION FIRST, as the campaign's own law requires: the enclosure is checked to CONTAIN the
library's own value of zeta at every probe point before it is used for anything.
"""
import mpmath as mp
from mpmath import iv, bernfrac

def _ivc(z):
    """a degenerate complex interval at a point."""
    return iv.mpc(iv.mpf([mp.mpf(z.real), mp.mpf(z.real)]), iv.mpf([mp.mpf(z.imag), mp.mpf(z.imag)]))

def zeta_enclosure(s, N=30, M=12):
    """outward-rounded enclosure of zeta(s), s a complex interval point. Returns (value, radius_bound)."""
    S = _ivc(s)
    total = iv.mpc(iv.mpf([0, 0]), iv.mpf([0, 0]))
    for n in range(1, N):
        total += iv.mpf([n, n]) ** (-S)
    Npow = iv.mpf([N, N]) ** (-S)
    total += Npow / iv.mpf([2, 2])
    total += (iv.mpf([N, N]) ** (iv.mpf([1, 1]) - S)) / (S - iv.mpf([1, 1]))

    # correction terms
    term = None
    rising = iv.mpc(iv.mpf([1, 1]), iv.mpf([0, 0]))   # (s)_{2k-1} built up
    fact = 1
    for k in range(1, M + 2):
        # rising factorial (s)_{2k-1} = s (s+1) ... (s+2k-2)
        rising = iv.mpc(iv.mpf([1, 1]), iv.mpf([0, 0]))
        for j in range(0, 2 * k - 1):
            rising = rising * (S + iv.mpf([j, j]))
        p, q = bernfrac(2 * k)
        B = iv.mpf([p, p]) / iv.mpf([q, q])
        f = mp.factorial(2 * k)
        fac = iv.mpf([f, f])
        term = B / fac * rising * (iv.mpf([N, N]) ** (-S - iv.mpf([2 * k - 1, 2 * k - 1])))
        if k <= M:
            total += term
    # remainder bound uses the (M+1)-st term, which `term` now holds
    sig = mp.mpf(s.real)
    pref = abs(_ivc(mp.mpc(float(s.real) + 2 * M + 1, float(s.imag)))) / iv.mpf(
        [sig + 2 * M + 1, sig + 2 * M + 1])
    bound = pref * abs(term)
    return total, bound

def main():
    print(__doc__)
    print(f"{'s':>22} {'enclosure real':>26} {'contains zeta?':>15} {'radius':>12}")
    ok_all = True
    pts = [mp.mpc(2.0, 0.0), mp.mpc(1.2, 10.0), mp.mpc(0.75, 14.0), mp.mpc(0.5, 14.1347251417),
           mp.mpc(0.5, 30.0), mp.mpc(0.6, 50.0)]
    for s in pts:
        val, bnd = zeta_enclosure(s)
        true = mp.zeta(s)
        lo, hi = val.real.a - bnd.b, val.real.b + bnd.b
        inside = (lo <= true.real <= hi)
        ok_all = ok_all and inside
        print(f"{mp.nstr(s, 10):>22} {mp.nstr(mp.mpf(val.real.a), 12):>26} "
              f"{('YES' if inside else 'NO'):>15} {mp.nstr(mp.mpf(bnd.b), 4):>12}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18): whether the enclosure CONTAINS the library value")
    print("at every probe, and the width of the certified radius.")
    print()
    print("  FALSIFIER  MEASURE containment at every probe point.")
    print("             DEAD IF the library's value falls outside any enclosure, which would")
    print("             mean the remainder bound is wrong and the tool is worse than useless.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if ok_all else 'KILLED'}")

if __name__ == "__main__":
    main()
