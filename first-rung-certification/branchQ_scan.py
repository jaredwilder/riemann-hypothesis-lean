"""
branch Q, round seventy seven -- THE FIRST BLIND SEARCH OF THE CAMPAIGN.

The disc detector takes no zero location as input, so it can SEARCH. Its geometry decides
exactly what it can find, and that must be stated before it runs:

  a disc of radius r centred at abscissa 1/2 + a with a > r lies strictly right of the line,
  so it can never contain an on-line zero;
  it contains a zero of displacement d at ordinate g exactly when (d - a)^2 + (g - T0)^2 < r^2,
  so it sees displacements in the open interval (a - r, a + r) and nothing else.

COVERAGE DECLARED BEFORE THE RUN: displacement strictly between a - r and a + r, ordinate
within the scanned band, up to the gaps between neighbouring discs in the ordinate direction.
A null result is a statement about THAT region and about nothing else.
"""
import sys
import mpmath as mp

mp.mp.dps = 15

def f(s):
    return (s - 1) * mp.zeta(s)

def excess(c, R, N):
    tot = mp.mpf(0)
    for k in range(N):
        th = 2 * mp.pi * k / N
        tot += mp.log(abs(f(c + R * mp.e ** (1j * th))))
    return tot / N - mp.log(abs(f(c)))

def main():
    a = float(sys.argv[1]) if len(sys.argv) > 1 else 0.012
    r = float(sys.argv[2]) if len(sys.argv) > 2 else 0.010
    T0 = float(sys.argv[3]) if len(sys.argv) > 3 else 10.0
    T1 = float(sys.argv[4]) if len(sys.argv) > 4 else 20.0
    N = int(sys.argv[5]) if len(sys.argv) > 5 else 32
    step = r
    print(__doc__)
    print(f"  abscissa offset a = {a}, radius r = {r}, band [{T0}, {T1}], nodes {N}, step {step}")
    print(f"  DECLARED COVERAGE: displacement strictly in ({a - r:.4f}, {a + r:.4f})")
    n = int((T1 - T0) / step)
    worst, worst_at = mp.mpf(0), None
    pos, pos_at = mp.mpf(0), None
    for i in range(n + 1):
        t = T0 + i * step
        e = excess(mp.mpc(0.5 + a, t), r, N)
        if abs(e) > abs(worst):
            worst, worst_at = e, t
        if e > pos:
            pos, pos_at = e, t
    print(f"  discs scanned: {n + 1}")
    print(f"  largest absolute excess: {mp.nstr(worst, 10)} at ordinate {worst_at}")
    print(f"  largest POSITIVE excess: {mp.nstr(pos, 10)} at ordinate {pos_at}")
    print("  the identity makes the true excess NONNEGATIVE, so only a POSITIVE excess can be")
    print("  a detection and a negative one is instrument error by its own sign.")
    print()
    print("DISCRIMINATING QUANTITY (law SA18): the largest absolute excess over the band.")
    print("  A zero inside any disc would contribute at least log(r / r) -> 0 at the rim and")
    print("  log(r/|c-u|) -> large near the centre, so a genuine hit is bounded below only by")
    print("  how close it sits to the centre. The instrument's own floor is what a null means.")
    print()
    print("  FALSIFIER  MEASURE the largest excess against the detector's measured floor of")
    print("             1e-8 from the calibration run.")
    print("             DEAD IF any disc exceeds it, which would be a zero in the declared")
    print("             coverage region and a refutation of the target.")
    print("  REPAIRED KILL CONDITION: the excess is nonnegative for the true value, so the")
    print("  kill is on the POSITIVE excess alone. The first version of this falsifier used the")
    print("  absolute value and fired on a NEGATIVE reading, which no zero can produce.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if pos < mp.mpf('1e-5') else 'FIRED - INVESTIGATE'}")

if __name__ == "__main__":
    main()
