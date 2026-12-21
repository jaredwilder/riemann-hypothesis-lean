"""
branch Q, round seventy six -- THE DISC DETECTOR, MEASURED.

K975, kernel-checked from the library's own mean-value theorem: if the circle average of
log|f| differs from log|f(centre)|, then f has a zero in the closed ball.

No ordinate list. No comparison world. No null configuration. The comparison value is the
function's own value at the centre.

On a disc lying strictly right of the critical line the target FORBIDS a zero, so a nonzero
excess there would exhibit one.

The integrand on a zero-free disc is analytic and periodic, so the trapezoid rule converges
geometrically -- the instrument is cheap exactly where it must be sharp.

ARMS
  CLEAN   discs strictly right of the line, where the target predicts exact equality
  POISON  a disc deliberately placed to swallow the first zero, where the detector must fire
"""
import math
import mpmath as mp

mp.mp.dps = 30

def f(s):
    return (s - 1) * mp.zeta(s)

def circle_average_log(c, R, N):
    tot = mp.mpf(0)
    for k in range(N):
        th = 2 * mp.pi * k / N
        tot += mp.log(abs(f(c + R * mp.e ** (1j * th))))
    return tot / N

def excess(c, R, N=64):
    return circle_average_log(c, R, N) - mp.log(abs(f(c)))

def main():
    print(__doc__)
    print("=== CLEAN ARM: discs strictly right of the line, radius 0.2, centre abscissa 0.75")
    print(f"{'centre ordinate':>16} {'N':>5} {'excess':>22}")
    worst = mp.mpf(0)
    for T0 in (5.0, 12.0, 14.1347251417, 20.0, 33.0, 50.0):
        for N in (32, 64):
            e = excess(mp.mpc(0.75, T0), 0.2, N)
            if N == 64 and abs(e) > worst:
                worst = abs(e)
            print(f"{T0:16.6f} {N:5d} {mp.nstr(e, 12):>22}")
    print()
    print("=== POISON ARM: a disc placed to swallow the first zero")
    for c, R in ((mp.mpc(0.6, 14.1347251417), 0.2), (mp.mpc(0.55, 14.1347251417), 0.1)):
        e = excess(c, R, 64)
        print(f"  centre {mp.nstr(c, 10)}  radius {R}   excess {mp.nstr(e, 10)}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    print(f"  largest clean excess at N = 64 : {mp.nstr(worst, 6)}")
    print()
    print("  FALSIFIER  MEASURE the clean arm against the poison arm.")
    print("             DEAD IF the clean excesses are not far smaller than the poison one,")
    print("             since the detector would then be unable to tell a zero-free disc from")
    print("             one containing a zero.")

if __name__ == "__main__":
    main()
