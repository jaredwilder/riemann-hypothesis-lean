"""
branch L, round forty seven -- CAN THE BRANCH BUILD A DETECTOR?

BN217: every reading this epoch took on the object was taken by an instrument holding the
object's own zero ordinates. A detector never has them.

The dependency has two different causes and they must not be pooled:
  ON the line   the ordinates are genuine SINGULARITIES of the integrand, and an unsplit rule
                is wrong by its own sign.
  RIGHT of it   the ordinates are only places where the integrand dips, so an unsplit rule is
                merely worse conditioned, not wrong.

This file measures the second case with the list REMOVED, which is the only configuration a
detector is ever in.
"""
import mpmath as mp
from branchL_exchanged import Q_exchanged
from branchL_beta_marginal2 import marginal

ORD = [14.134725142, 21.022039639, 25.010857580, 30.424876126, 32.935061588,
       37.586178159, 40.918719012, 43.327073281, 48.005150881, 49.773832478]

def main():
    print(__doc__)
    f = lambda s: (s - 1) * mp.zeta(s)
    print("=== the squared-displacement aggregate, left edge sweeping down to the line")
    print(f"{'T':>6} {'arm':>8} {'Q(T)':>20}")
    agg = {}
    for T in (20.0, 30.0):
        sp = tuple(g for g in ORD if g < T)
        for name, s in (("TOLD", sp), ("BLIND", ())):
            v = Q_exchanged(f, 1.2, T, splits=s, dps=20, N=800)
            agg[(T, name)] = v
            print(f"{T:6.1f} {name:>8} {v: 20.12f}")
    print()
    print("=== the horizontal marginal, nodes offset from the line, T = 30")
    out = {}
    for name, s in (("TOLD", tuple(g for g in ORD if g < 30.0)), ("BLIND", ())):
        m = marginal(f, 1.2, 30.0, s, n=10, N=800, dps=20)
        worst = min(w for _, w in m)
        tot = sum(w for _, w in m)
        out[name] = (worst, tot)
        gate = "PASS" if worst > -1e-6 else "FAIL"
        print(f"  {name:>6}   total mass {tot: .9f}   worst bin {worst: .3e}   D901 gate {gate}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    for T in (20.0, 30.0):
        print(f"  aggregate T={T}: told {agg[(T,'TOLD')]: .3e}   blind {agg[(T,'BLIND')]: .3e}")
    print(f"  marginal total mass: told {out['TOLD'][1]: .3e}   blind {out['BLIND'][1]: .3e}")
    print()
    print("  FALSIFIER  MEASURE the blind readings against the smallest planted signal this")
    print("             epoch resolved, two ten-thousandths of a zero.")
    print("             DEAD IF a blind reading exceeds that, since the instrument would then")
    print("             be unable to see the smallest violation it was built to see.")
    worst_blind = max(abs(agg[(20.0, 'BLIND')]), abs(agg[(30.0, 'BLIND')]), abs(out['BLIND'][1]))
    print(f"  worst blind reading : {worst_blind: .3e}   threshold : 2.0e-04")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if worst_blind < 2e-4 else 'KILLED'}")

if __name__ == "__main__":
    main()
