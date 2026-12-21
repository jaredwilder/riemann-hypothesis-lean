"""
branch N, round forty three -- A CRITERION COMPUTABLE WITHOUT EVER LOOKING AT A ZERO.

BN216 after the bridge: what lies beyond the explicit formula is a SIGN condition quantified
over a function space. A sign condition has one property the readings of branch L never had --
a single negative value REFUTES the target outright. So the criterion is falsifiable at finite
cost in a way no positive reading is.

Li's criterion is the diagonal instance:

    lambda_n = (1/(n-1)!) * d^n/ds^n [ s^(n-1) log xi(s) ] at s = 1

and the target holds if and only if lambda_n >= 0 for every n >= 1. The right-hand side is
Taylor data of the completed function at s = 1. **No zero is evaluated anywhere in this file.**

FALSIFIER, at birth: MEASURE lambda_n for n = 1..N. THE CLAIM IS DEAD IF any lambda_n is
negative by more than the differentiation error at that order -- and that death is the target's
death, not this branch's.
"""
import sys
import mpmath as mp

def xi(s):
    """the completed function, written so the pole is cancelled before evaluation."""
    return mp.mpf(1)/2 * s * mp.power(mp.pi, -s/2) * mp.gamma(s/2) * ((s - 1) * mp.zeta(s))

def lam(n, dps, radius):
    mp.mp.dps = dps
    f = lambda s: mp.power(s, n - 1) * mp.log(xi(s))
    d = mp.diff(f, mp.mpf(1), n, method='quad', radius=radius)
    return d / mp.factorial(n - 1)

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    dps = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    print(__doc__)
    print(f"  working precision {dps}, Cauchy radius 0.4, orders 1..{N}")
    print()
    print(f"{'n':>4} {'lambda_n':>26} {'sign':>6}")
    vals = []
    neg = []
    for n in range(1, N + 1):
        v = mp.re(lam(n, dps, mp.mpf('0.4')))
        vals.append((n, v))
        sgn = '+' if v > 0 else ('0' if v == 0 else 'NEGATIVE')
        if v < 0:
            neg.append((n, v))
        print(f"{n:4d} {mp.nstr(v, 18):>26} {sgn:>6}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    print(f"  smallest value over the range : {mp.nstr(min(v for _, v in vals), 12)}")
    print(f"  count of negative values      : {len(neg)}")
    print()
    print("  FALSIFIER  MEASURE every value in the range.")
    print("             DEAD IF any is negative, and that death is the TARGET's.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if not neg else 'KILLED'}")
    print()
    print("  READS_AS a THRESHOLD and never a verdict in the surviving direction: these orders")
    print("  correspond to the low zeros, a region the target is already known to satisfy, so")
    print("  survival here measures the instrument. Only a NEGATIVE value would carry force.")

if __name__ == "__main__":
    main()
