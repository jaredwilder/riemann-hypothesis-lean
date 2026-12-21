"""
branch L, round three, second probe -- IS THE FLOOR THE INSTRUMENT OR THE MATHEMATICS?

The floor grew from 7.3e-3 to 7.3e-2 as the left edge descended from 1/2 + 0.05 to
1/2 + 0.001, which caps the reader's resolution at d_min about 1.2e-2. A growing floor is
only interesting if it is intrinsic. Hold the edge fixed at the worst row and move ONLY the
quadrature resolution. If the floor falls with N, the cap is the instrument and the
resolution claim of the first probe is about Simpson, not about zeta.
"""
import mpmath as mp
from branchL_littlewood_instrument import littlewood

mp.mp.dps = 30

def main():
    print(__doc__)
    f = lambda s: (s - 1) * mp.zeta(s)
    a, b, T = 0.501, 3.0, 30.0
    print(f"  a = {a}, b = {b}, T = {T}; truth under RH is exactly 0")
    print()
    print(f"{'N = M':>8}  {'L(measured)':>14}  {'floor |L|':>11}  {'ratio to previous':>18}")
    prev = None
    for N in (1500, 3000, 6000, 12000):
        L = littlewood(f, a, b, T, N=N, M=N)
        r = abs(L) / prev if prev else float("nan")
        print(f"{N:8d}  {L: 14.9f}  {abs(L):11.3e}  {r:18.4f}")
        prev = abs(L)
    print()
    print("DISCRIMINATING QUANTITY: the ratio column. A floor that is INTRINSIC does not move")
    print("with N. A floor that is SIMPSON error on the argument legs falls like a power of N.")

if __name__ == "__main__":
    main()
