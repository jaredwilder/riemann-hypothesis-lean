"""
branch L, round sixty five -- DOES THE BLIND REACH SURVIVE HEIGHT?

Every blind reading so far sits at height thirty. The one remaining question about this
instrument that is not already answered is how its blind error scales with the height, because
that is what decides whether the reader could ever be pushed to a height where the target is
not already known.

Uniform panels of a FIXED width, placed in ignorance, at three heights.
"""
import sys
import mpmath as mp
from branchL_exchanged import Q_exchanged

def main():
    f = lambda s: (s - 1) * mp.zeta(s)
    print(__doc__)
    print(f"{'T':>7} {'panel width':>12} {'panels':>7} {'Q(T) blind':>20} {'|error|':>12}")
    rows = []
    for T in (30.0, 60.0, 100.0):
        w = 1.0
        K = int(T / w)
        sp = tuple(w * i for i in range(1, K))
        v = Q_exchanged(f, 1.2, T, splits=sp, dps=20, N=800)
        rows.append((T, v))
        print(f"{T:7.1f} {w:12.2f} {K-1:7d} {v: 20.12f} {abs(v): 12.3e}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18): the error column against the height.")
    if len(rows) >= 2:
        import math
        for i in range(1, len(rows)):
            r = abs(rows[i][1]) / abs(rows[i-1][1]) if rows[i-1][1] else float('inf')
            print(f"  T {rows[i-1][0]:.0f} -> {rows[i][0]:.0f} : error ratio {r: .2f}")
    print()
    print("  FALSIFIER  MEASURE the blind error at fixed panel width against the height.")
    print("             DEAD IF it grows faster than linearly in the height, since the reader")
    print("             would then lose reach faster than panels can be added.")

if __name__ == "__main__":
    main()
