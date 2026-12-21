"""
branch L, round two -- the LEGAL null, and the conviction of round one.

Round one measured the Littlewood functional against a null built from ONE displaced zero.
That configuration is not a possible zeta configuration. The functional equation forces
zeros into reflected pairs, so a zero at 1/2 + d + i*gamma is accompanied by one at
1/2 - d + i*gamma at the SAME height. Round one's adversary was inadmissible, and its
selectivity of 421 was measured against a world that cannot exist -- the same disease that
killed the epoch-30 headline, one epoch later.

This file runs the legal null and reports what it does to the round-one number, then tests
the repair: move the left edge of the rectangle from a < 1/2 to a > 1/2.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import littlewood, planted

mp.mp.dps = 25

def symmetric(ds_at):
    """upper-half-strip zero set obeying the functional equation pairing beta <-> 1-beta.

    ds_at maps an ordinate to a displacement d; d = 0 is an on-line zero (one zero),
    d > 0 is a reflected pair at 1/2 +- d.
    """
    zs = []
    for gamma, d in ds_at:
        if d == 0.0:
            zs.append(mp.mpc(0.5, gamma))
            zs.append(mp.mpc(0.5, gamma))     # multiplicity two, so the count matches a pair
        else:
            zs.append(mp.mpc(0.5 + d, gamma))
            zs.append(mp.mpc(0.5 - d, gamma))
    return zs

def truth(zs, a, b):
    return 2 * math.pi * sum(float(z.real) - a for z in zs if a < float(z.real) < b)

def run(a, b, T, label):
    cases = [
        ("NULL       four on-line zeros at gamma = 5, 10, 15, 20",
         symmetric([(5.0, 0.0), (10.0, 0.0), (15.0, 0.0), (20.0, 0.0)])),
        ("NULL_REARR the same four, ordinates 3, 8, 12, 18",
         symmetric([(3.0, 0.0), (8.0, 0.0), (12.0, 0.0), (18.0, 0.0)])),
        ("VIOLATION  one reflected pair pushed to d = 0.05 at gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.05), (15.0, 0.0), (20.0, 0.0)])),
        ("VIOLATION  one reflected pair pushed to d = 0.20 at gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.0), (20.0, 0.0)])),
        ("VIOLATION  the same d = 0.20 pair moved to gamma = 17",
         symmetric([(5.0, 0.0), (17.0, 0.20), (15.0, 0.0), (20.0, 0.0)])),
    ]
    print()
    print(f"=== {label}:  a = {a},  b = {b},  T = {T}")
    w = max(len(c[0]) for c in cases)
    print(f"{'case'.ljust(w)}   L(measured)      2pi*sum(beta-a)")
    vals = []
    for name, zs in cases:
        L = littlewood(planted(zs), a, b, T)
        vals.append(L)
        print(f"{name.ljust(w)}   {L: 14.9f}   {truth(zs, a, b): 14.9f}")
    null = sum(vals[:2]) / 2.0
    spread = abs(vals[0] - vals[1])
    sig05 = abs(vals[2] - null)
    print(f"  null spread                       : {spread: .3e}")
    print(f"  d=0.05 signal above the null      : {sig05: .9f}")
    print(f"  d=0.20 signal above the null      : {abs(vals[3]-null): .9f}")
    print(f"  d=0.20 at the other ordinate      : {abs(vals[4]-null): .9f}")
    print(f"  SELECTIVITY                       : {sig05/spread if spread else float('inf'):.3e}")
    return sig05 / spread if spread else float("inf")

def zeta_contact(a, b, T):
    f = lambda s: (s - 1) * mp.zeta(s)
    L = littlewood(f, a, b, T)
    print()
    print(f"=== REAL ZETA CONTACT:  a = {a},  b = {b},  T = {T}")
    print(f"  L((s-1)zeta, a, b, T)             : {L: .9f}")
    print(f"  RH predicts                       :  0.000000000")
    print( "  meaning of a nonzero value        :  2*pi*sum(beta - a) over zeros with beta > a")
    return L

def main():
    print(__doc__)
    s_below = run(0.4, 3.0, 20.0, "LEFT EDGE BELOW THE LINE (round one's rectangle)")
    s_above = run(0.55, 3.0, 20.0, "LEFT EDGE ABOVE THE LINE (the repair)")
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    print(f"  selectivity with a < 1/2 : {s_below:.3e}")
    print(f"  selectivity with a > 1/2 : {s_above:.3e}")
    print(f"  round one reported       : 4.212e+02, against an inadmissible adversary")
    print()
    print("  FALSIFIER  MEASURE the selectivity of the a < 1/2 reader against the LEGAL null.")
    print("             DEAD IF the ratio is at or below 1.5.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if s_below > 1.5 else 'KILLED'}")
    zeta_contact(0.55, 3.0, 30.0)

if __name__ == "__main__":
    main()
