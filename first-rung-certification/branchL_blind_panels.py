"""
branch L, round fifty one -- THE BLIND REPAIR: PANELS PLACED WITHOUT KNOWING THE ZEROS.

BN217 named its own repair: panel placement that does not require the ordinate list. The told
instrument places one panel boundary at each zero; a blind instrument cannot. But it can place
MANY boundaries, uniformly, knowing nothing -- and a uniform grid fine enough to separate the
dips does the same work as a list that names them.

The question is a number: how fine must a blind uniform grid be before the aggregate's floor
comes down to the told instrument's?
"""
import mpmath as mp
from branchL_exchanged import Q_exchanged

ORD = [14.134725142, 21.022039639, 25.010857580, 30.424876126, 32.935061588,
       37.586178159, 40.918719012, 43.327073281, 48.005150881, 49.773832478]

def main():
    print(__doc__)
    f = lambda s: (s - 1) * mp.zeta(s)
    T = 30.0
    told = tuple(g for g in ORD if g < T)
    print(f"{'arm':>22} {'panels':>7} {'Q(30)':>20}")
    rows = []
    v = Q_exchanged(f, 1.2, T, splits=told, dps=20, N=800)
    print(f"{'TOLD (3 ordinates)':>22} {3:7d} {v: 20.12f}")
    rows.append(("TOLD", 3, v))
    for K in (0, 8, 30, 120):
        sp = tuple(T * i / K for i in range(1, K)) if K else ()
        v = Q_exchanged(f, 1.2, T, splits=sp, dps=20, N=800)
        rows.append((f"BLIND uniform", K, v))
        print(f"{'BLIND uniform':>22} {max(K-1,0):7d} {v: 20.12f}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    told_v = abs(rows[0][2])
    for name, K, v in rows[1:]:
        print(f"  blind with {max(K-1,0):4d} panel boundaries : {abs(v): .3e}   ratio to told : "
              f"{(abs(v)/told_v if told_v else float('inf')): .2e}")
    print()
    print("  FALSIFIER  MEASURE the blind floor as the uniform grid is refined.")
    print("             DEAD IF it does not fall, which would mean the deficit is not panel")
    print("             placement and BN217's named repair is wrong.")
    blind = [abs(v) for n, K, v in rows[1:]]
    ok = blind[-1] < blind[0] / 10
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if ok else 'KILLED'}")

if __name__ == "__main__":
    main()
