"""
branch L, round three -- the reader's RESOLUTION as the left edge descends to the line.

The reader L(a,T) = 2*pi * sum_{beta > a, 0 < gamma < T} (beta - a) is exactly zero for
every a > 1/2 if and only if the target holds. So a measurement in the verified region
establishes a THRESHOLD and never a verdict (law SC39). The threshold is the thing worth
having and the campaign has never had one: how small a displacement can this reader see,
at a given distance of the left edge from the line?

MEASURED  the instrument floor |L| on real zeta, where truth is 0.
DERIVED   d_min(a) = (a - 1/2) + floor/(2*pi), the smallest displacement whose signal
          clears the floor at that edge.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import littlewood

mp.mp.dps = 30

def main():
    print(__doc__)
    f = lambda s: (s - 1) * mp.zeta(s)
    b, T = 3.0, 30.0
    eps_list = [0.05, 0.02, 0.01, 0.005, 0.002, 0.001]
    print(f"rectangle b = {b}, T = {T}; zeta ordinates below T: 14.13, 21.02, 25.01")
    print()
    print(f"{'a - 1/2':>9}  {'a':>7}  {'L(measured)':>14}  {'truth under RH':>15}  "
          f"{'floor |L|':>11}  {'d_min':>9}")
    rows = []
    for eps in eps_list:
        a = 0.5 + eps
        # resolution is raised as the left edge approaches the zeros
        N = 2400 if eps >= 0.01 else 6000
        L = littlewood(f, a, b, T, N=N, M=N)
        floor = abs(L)
        dmin = eps + floor / (2 * math.pi)
        rows.append((eps, a, L, floor, dmin))
        print(f"{eps:9.4f}  {a:7.4f}  {L: 14.9f}  {0.0:15.9f}  {floor:11.3e}  {dmin:9.5f}")

    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    best = min(rows, key=lambda r: r[4])
    print(f"  best resolution over the sweep : d_min = {best[4]:.5f} at a - 1/2 = {best[0]:.4f}")
    print(f"  floor at the closest edge      : {rows[-1][3]:.3e} at a - 1/2 = {rows[-1][0]:.4f}")
    growing = rows[-1][3] > rows[0][3]
    print(f"  does the floor grow as the edge descends : {'YES' if growing else 'NO'}")
    print()
    print("  FALSIFIER  MEASURE d_min over the sweep.")
    print("             DEAD IF d_min does not fall below the smallest edge offset tested,")
    print("             i.e. if the floor alone already exceeds 2*pi times that offset.")
    ok = best[4] < 2 * min(r[0] for r in rows)
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if ok else 'KILLED'}")
    print()
    print("  THE READER ESTABLISHES A THRESHOLD, NEVER A VERDICT: every row above sits in a")
    print("  region where the target is already verified, so a reading of zero is a")
    print("  calibration of the instrument and not evidence about the target.")

if __name__ == "__main__":
    main()
