"""
branch Q, round eighty three -- INTEGRATING THE BLIND EXCESS COUNTS THE ZEROS.

The scan of round seventy seven had coverage GAPS: a union of discs is not a rectangle, and a
null over the union says nothing about what fell between. Integrating the excess over the
CENTRE removes the gaps entirely.

For a single zero at u, the set of centres whose disc of radius r contains u is the disc of
radius r about u, and

    int_{|c-u| < r} log(r / |c-u|) dc = int_0^r log(r/rho) 2 pi rho d rho = pi r^2 / 2,

a constant that does not depend on where the zero is. So

    int int excess(c) dc  =  (pi r^2 / 2) * (number of zeros fully surrounded by the region),

and the count of zeros right of the line is a blind double integral of a blind reading, with no
gaps, no null world and no zero location anywhere in it.

VERIFIED HERE on a synthetic function with ONE planted zero, where the answer is known.
"""
import math
import mpmath as mp

mp.mp.dps = 20

def excess(f, c, R, N):
    tot = mp.mpf(0)
    for k in range(N):
        th = 2 * mp.pi * k / N
        tot += mp.log(abs(f(c + R * mp.e ** (1j * th))))
    return tot / N - mp.log(abs(f(c)))

def main():
    print(__doc__)
    r = mp.mpf('0.2')
    C = mp.pi * r**2 / 2
    print(f"  radius r = {r}, predicted constant pi r^2 / 2 = {mp.nstr(C, 12)}")
    print()
    for zre, zim in ((0.7, 0.0), (0.3, 0.4)):
        u = mp.mpc(zre, zim)
        f = lambda s: (s - u) * (s - mp.mpc(5.0, 5.0))     # one zero near the origin, one far away
        print(f"=== planted zero at {mp.nstr(u, 6)}, a second zero far outside the grid")
        for M in (20, 40, 80):
            h = mp.mpf('2.0') / M
            tot = mp.mpf(0)
            for i in range(M):
                for j in range(M):
                    c = mp.mpc(float(zre) - 1 + float((i + mp.mpf('0.5')) * h),
                               float(zim) - 1 + float((j + mp.mpf('0.5')) * h))
                    tot += excess(f, c, r, 16) * h * h
            print(f"    grid {M}x{M}   integral {mp.nstr(tot, 10):>16}   ratio to pi r^2/2 "
                  f"{mp.nstr(tot / C, 8)}")
        print()
    print("DISCRIMINATING QUANTITY (law SA18): the ratio of the integral to pi r squared over two,")
    print("which the derivation says is the number of zeros the grid surrounds, here exactly one.")
    print()
    print("  FALSIFIER  MEASURE the ratio as the grid refines.")
    print("             DEAD IF it does not approach one, since the count would then not be a")
    print("             count and the identity behind it would be wrong.")

if __name__ == "__main__":
    main()
