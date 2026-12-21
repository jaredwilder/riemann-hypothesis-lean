"""
branch Q, round eighty one -- THE FLOOR IS A FUNCTION OF THE MARGIN.

BN220: the detector's floor is set by how close its circle passes to an on-line zero, and the
calibration measured only circles far from every zero.

The margin matters because it is FORCED. A disc of radius r centred at abscissa 1/2 + a with
a > r sees displacements in (a - r, a + r), so reaching small displacements drives a and r
together and the closest approach of the circle to the line, m = a - r, to zero with them. The
floor at small margin is therefore the instrument's real limit on how small a displacement it
can ever see.

Measured here at a fixed ordinate where an on-line zero sits, so the circle passes as close to
one as the margin allows.
"""
import mpmath as mp

mp.mp.dps = 25

def f(s):
    return (s - 1) * mp.zeta(s)

def excess(c, R, N):
    tot = mp.mpf(0)
    for k in range(N):
        th = 2 * mp.pi * k / N
        tot += mp.log(abs(f(c + R * mp.e ** (1j * th))))
    return tot / N - mp.log(abs(f(c)))

def main():
    print(__doc__)
    g = mp.mpf('14.134725141734693')
    r = mp.mpf('0.01')
    print(f"  radius held at {r}, centre ordinate at the first zero, margin m = a - r")
    print(f"{'margin':>10} {'nodes':>6} {'excess':>24}")
    rows = []
    for m in ('0.05', '0.01', '0.003', '0.001'):
        for N in (32, 128, 512):
            a = r + mp.mpf(m)
            e = excess(mp.mpc(mp.mpf('0.5') + a, g), r, N)
            rows.append((float(m), N, e))
            print(f"{m:>10} {N:6d} {mp.nstr(e, 12):>24}")
        print()
    print("DISCRIMINATING QUANTITY (law SA18): the excess against the margin, and whether")
    print("raising the node count buys the margin back.")
    for m in (0.05, 0.01, 0.003, 0.001):
        vals = [abs(e) for mm, N, e in rows if mm == m]
        if len(vals) == 3 and vals[0] > 0:
            print(f"  margin {m:6.3f}: 32 nodes {mp.nstr(vals[0],4)}, 128 nodes {mp.nstr(vals[1],4)},"
                  f" 512 nodes {mp.nstr(vals[2],4)}")
    print()
    print("  FALSIFIER  MEASURE the floor at the smallest margin as the node count rises.")
    print("             DEAD IF the floor does not fall with nodes, since the margin would then")
    print("             be an absolute limit rather than a price.")

if __name__ == "__main__":
    main()
