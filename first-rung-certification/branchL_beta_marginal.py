"""
branch L, round fifteen -- THE HORIZONTAL MARGINAL IS A BOUNDARY OBSERVABLE.

L(a,T) = 2*pi * sum_{beta > a, gamma < T} (beta - a) is, as a function of its own left edge a:
  * continuous, convex, nonincreasing on [1/2, b],
  * piecewise LINEAR, with slope -2*pi * #{beta > a},
  * identically zero for a beyond the largest real part.

So its distributional second derivative in a is 2*pi times the COUNTING MEASURE of the real
parts of the zeros below T:

        d^2/da^2  L(a,T)  =  2*pi * sum_{gamma < T} delta(a - beta).

The second moment of round five is one functional of that measure. The measure ITSELF is the
boundary observable, and the target is the statement that it is a single atom at one half of
mass N(T). This file recovers the measure from second differences of L on a grid and checks it
against the planted truth.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import littlewood, planted
from branchL_reflection_null import symmetric

mp.mp.dps = 25

def marginal(f, b, T, lo=0.5, n=24, N=1200):
    """second differences of L on a uniform grid -> mass per bin, in units of one zero."""
    h = (b - lo) / n
    a = [lo + i * h for i in range(n + 1)]
    L = [littlewood(f, x, b, T, N=N, M=N) for x in a]
    # mass in bin i (centred at a[i]) = (L[i-1] - 2 L[i] + L[i+1]) / (2*pi*h)
    out = []
    for i in range(1, n):
        out.append((a[i], (L[i - 1] - 2 * L[i] + L[i + 1]) / (2 * math.pi * h)))
    return out

def main():
    print(__doc__)
    b, T = 1.2, 20.0
    worlds = [
        ("ON-LINE   four zeros, all on the line",
         symmetric([(5.0, 0.0), (10.0, 0.0), (15.0, 0.0), (20.0, 0.0)])),
        ("VIOLATION one pair pushed to d = 0.20",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.0), (20.0, 0.0)])),
        ("VIOLATION two pairs, d = 0.20 and d = 0.10",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.10), (20.0, 0.0)])),
    ]
    for name, zs in worlds:
        print()
        print(f"=== {name}")
        truth = {}
        for z in zs:
            r = round(float(z.real), 6)
            truth[r] = truth.get(r, 0) + 1
        print(f"    planted real parts right of the line : "
              f"{ {k: v for k, v in sorted(truth.items()) if k > 0.5001} }")
        m = marginal(planted(zs), b, T)
        shown = [(x, w) for x, w in m if abs(w) > 1e-6]
        print(f"    recovered atoms (mass > 1e-6), a and mass in units of one zero:")
        for x, w in shown:
            print(f"       a = {x: .5f}   mass = {w: .6f}")
        if not shown:
            print("       none above threshold")
        print(f"    total recovered mass right of the line : {sum(w for _, w in m): .6f}")

if __name__ == "__main__":
    main()
