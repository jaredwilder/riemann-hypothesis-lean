"""
branch L, round twenty five -- the marginal READ ON ZETA.

The repaired marginal recovers the whole horizontal distribution of a planted world exactly:
total mass to six decimals, each atom to four, every bin nonnegative under the gate the sealed
convexity forces. This file points it at the actual object.

Every height reachable here is inside the verified region, so a reading of zero mass right of
the line is a THRESHOLD and never a verdict. What it establishes is the scale at which this
instrument can say "no zero here" about zeta itself.
"""
import sys
import mpmath as mp
from branchL_beta_marginal2 import marginal

ORD = [14.134725142, 21.022039639, 25.010857580, 30.424876126, 32.935061588,
       37.586178159, 40.918719012, 43.327073281, 48.005150881, 49.773832478]

def main():
    T = float(sys.argv[1]) if len(sys.argv) > 1 else 30.0
    n = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    f = lambda s: (s - 1) * mp.zeta(s)
    sp = tuple(g for g in ORD if g < T)
    print(__doc__)
    print(f"  T = {T}, bins = {n}, zeros below T = {len(sp)}, right edge 1.2")
    m = marginal(f, 1.2, T, sp, n=n, N=1000, dps=25)
    worst = min(w for _, w in m)
    gate = "PASS" if worst > -1e-6 else "FAIL"
    print(f"  D901 GATE, most negative bin mass = {worst: .3e}  ->  {gate}")
    print(f"  {'a':>10}  {'mass':>14}")
    for x, w in m:
        print(f"  {x:10.5f}  {w: 14.9f}")
    tot = sum(w for _, w in m)
    print(f"  TOTAL recovered mass right of the line : {tot: .9f}")
    print(f"  the target predicts                    :  0.000000000")
    print()
    print("  FALSIFIER  MEASURE the recovered mass right of the line.")
    print("             DEAD IF the gate fails, or the total mass exceeds one tenth of a zero.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if gate == 'PASS' and abs(tot) < 0.1 else 'KILLED'}")
    print("  READS_AS a THRESHOLD and never a verdict: this height is inside the verified region.")

if __name__ == "__main__":
    main()
