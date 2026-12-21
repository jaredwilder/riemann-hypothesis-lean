"""
branch L, round eight -- the exchanged aggregate READ ON ZETA.

Q(T) = sum over nontrivial zeros with ordinate below T of the squared displacement from the
critical line, computed entirely from boundary data. The target says Q(T) = 0 for every T.
Every height reachable here is inside the verified region, so a reading of zero is a
THRESHOLD and never a verdict (law SC39) -- what it establishes is the size of the null the
reader achieves ON ZETA, which the campaign has never had.
"""
import sys
import mpmath as mp
from branchL_exchanged import Q_exchanged

ORD = [14.134725142, 21.022039639, 25.010857580, 30.424876126, 32.935061588,
       37.586178159, 40.918719012, 43.327073281, 48.005150881, 49.773832478]

def main():
    Ts = [float(x) for x in sys.argv[1:]] or [20.0, 30.0]
    f = lambda s: (s - 1) * mp.zeta(s)
    print(__doc__)
    print(f"{'T':>8}  {'zeros below T':>13}  {'Q(T) measured':>18}  {'target predicts':>15}")
    for T in Ts:
        n = sum(1 for g in ORD if g < T)
        q = Q_exchanged(f, 1.2, T, splits=tuple(g for g in ORD if g < T), dps=20, N=800)
        print(f"{T:8.1f}  {n:13d}  {q: 18.12f}  {0.0:15.1f}")

if __name__ == "__main__":
    main()
