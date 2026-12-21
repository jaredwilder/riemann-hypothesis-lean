"""
branch L, round three, third probe -- the second probe varied the WRONG KNOB.

Sweeping N and M left the reading byte-identical at 7.304e-02, which proves only that the
argument legs are not the cause; the two logarithm integrals run under an ADAPTIVE
quadrature that N does not touch. A probe that cannot move the suspected cause measures
nothing, and reporting it as evidence of an intrinsic floor would have been the
self-certifying instrument.

Right knobs, each independent:
  (1) the right edge b. The functional cannot depend on b, since the strip to the right of
      1/2 carries no zeros under the target. A reading that MOVES with b is a defect of the
      instrument or of the identity, not a fact about zeta.
  (2) the working precision dps.
"""
import mpmath as mp
from branchL_littlewood_instrument import littlewood

def main():
    print(__doc__)
    f = lambda s: (s - 1) * mp.zeta(s)
    a, T = 0.55, 30.0
    print("  (1) RIGHT-EDGE INDEPENDENCE.  a = 0.55, T = 30, truth under RH is 0 for every b")
    print(f"{'b':>8}  {'L(measured)':>14}")
    for b in (2.0, 3.0, 5.0, 8.0, 12.0):
        mp.mp.dps = 30
        print(f"{b:8.1f}  {littlewood(f, a, b, T, N=1200, M=1200): 14.9f}")
    print()
    print("  (2) PRECISION INDEPENDENCE.  a = 0.55, b = 3, T = 30")
    print(f"{'dps':>8}  {'L(measured)':>14}")
    for d in (15, 25, 35, 45):
        mp.mp.dps = d
        print(f"{d:8d}  {littlewood(f, a, b if False else 3.0, T, N=1200, M=1200): 14.9f}")
    print()
    print("DISCRIMINATING QUANTITY: whether either column moves at all.")

if __name__ == "__main__":
    main()

def deeper():
    """does the floor keep falling, or does it stop at 4e-3?"""
    f = lambda s: (s - 1) * mp.zeta(s)
    print()
    print("  (3) DEEPER PRECISION, and the argument legs raised with it.")
    print(f"{'dps':>8}  {'N=M':>7}  {'L(measured)':>14}")
    for d, N in ((45, 1200), (45, 4800), (60, 4800), (80, 4800)):
        mp.mp.dps = d
        print(f"{d:8d}  {N:7d}  {littlewood(f, 0.55, 3.0, 30.0, N=N, M=N): 14.9f}")
