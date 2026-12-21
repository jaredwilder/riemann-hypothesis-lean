"""
branch L, round five -- THE AGGREGATE READER, and it is the SECOND moment.

K904 sealed the blindness of the first moment: reflection forces sum(beta - 1/2) = 0
whatever the zeros do. The second moment is not blind, because squares do not cancel under
beta -> 1 - beta. The question was whether it can be read from boundary data, which is what
made the first moment attractive in the first place.

It can, and by integrating the reader in its own left edge:

    int_{1/2}^{b} L(a,T) da
        = 2*pi * int_{1/2}^{b} sum_{beta > a} (beta - a) da
        = 2*pi * sum_{beta > 1/2} int_{1/2}^{beta} (beta - a) da
        = pi * sum_{beta > 1/2} (beta - 1/2)^2
        = (pi/2) * sum_{ALL zeros, gamma < T} (beta - 1/2)^2      (by the reflection pairing)

so  Q(T) := (2/pi) * int_{1/2}^{b} L(a,T) da  =  sum_{gamma < T} (beta - 1/2)^2 ,

which is zero if and only if every zero below T lies on the line, is invariant under every
rearrangement along the line, and never sees the reflection cancel it. Unwinding L, Q is a
DOUBLE integral of log|zeta| over a rectangle in the strip plus argument terms: no zero
location enters anywhere.

This file tests the identity on planted configurations where the truth is known, then reads
it on zeta.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import littlewood, planted
from branchL_reflection_null import symmetric

mp.mp.dps = 30

def Q(f, b, T, lo, nodes=9, N=800):
    """(2/pi) * int_lo^b L(a,T) da by Simpson on `nodes` points."""
    h = (b - lo) / (nodes - 1)
    vals = [littlewood(f, lo + i * h, b, T, N=N, M=N) for i in range(nodes)]
    s = vals[0] + vals[-1]
    for i in range(1, nodes - 1):
        s += (4 if i % 2 else 2) * vals[i]
    return (2 / math.pi) * s * h / 3.0

def truth(zs):
    return sum((float(z.real) - 0.5) ** 2 for z in zs)

def main():
    print(__doc__)
    b, T, lo = 1.2, 20.0, 0.5 + 1e-4
    cases = [
        ("NULL       four on-line zeros at gamma = 5, 10, 15, 20",
         symmetric([(5.0, 0.0), (10.0, 0.0), (15.0, 0.0), (20.0, 0.0)])),
        ("NULL_REARR the same four, ordinates 3, 8, 12, 18",
         symmetric([(3.0, 0.0), (8.0, 0.0), (12.0, 0.0), (18.0, 0.0)])),
        ("VIOLATION  one reflected pair at d = 0.20, gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.0), (20.0, 0.0)])),
        ("VIOLATION  the same pair moved to gamma = 17",
         symmetric([(5.0, 0.0), (17.0, 0.20), (15.0, 0.0), (20.0, 0.0)])),
        ("VIOLATION  one reflected pair at d = 0.05, gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.05), (15.0, 0.0), (20.0, 0.0)])),
    ]
    w = max(len(c[0]) for c in cases)
    print(f"{'case'.ljust(w)}   {'Q(measured)':>14}   {'sum (beta-1/2)^2':>17}")
    vals = []
    for name, zs in cases:
        q = Q(planted(zs), b, T, lo)
        vals.append(q)
        print(f"{name.ljust(w)}   {q: 14.9f}   {truth(zs): 17.9f}")

    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    spread = abs(vals[0] - vals[1])
    null = (vals[0] + vals[1]) / 2
    print(f"  null spread over the two on-line worlds : {spread: .3e}")
    print(f"  d=0.20 above the null                   : {vals[2]-null: .9f}   (truth 0.080000000)")
    print(f"  same d=0.20 at the other ordinate       : {vals[3]-null: .9f}")
    print(f"  d=0.05 above the null                   : {vals[4]-null: .9f}   (truth 0.005000000)")
    print(f"  height spread of the d=0.20 reading     : {abs(vals[2]-vals[3]): .3e}")
    sel = abs(vals[4] - null) / spread if spread else float("inf")
    print(f"  SELECTIVITY at the smallest violation   : {sel:.3e}")
    print("  BN211 threshold to beat: 1.5")
    print()
    print("  FALSIFIER  MEASURE the null spread against the d=0.05 signal.")
    print("             DEAD IF the ratio is at or below 1.5, or the d=0.20 reading moves")
    print("             with the ordinate by more than the null spread.")
    ok = sel > 1.5 and abs(vals[2] - vals[3]) < spread
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if ok else 'KILLED'}")

    f = lambda s: (s - 1) * mp.zeta(s)
    print()
    print("=== REAL ZETA CONTACT")
    for T0 in (20.0, 30.0):
        q = Q(f, 1.2, T0, lo)
        print(f"  Q(T = {T0})  =  {q: .9f}      the target predicts exactly 0")
    print("  READS_AS a THRESHOLD and never a verdict: these heights are already verified.")

if __name__ == "__main__":
    main()
