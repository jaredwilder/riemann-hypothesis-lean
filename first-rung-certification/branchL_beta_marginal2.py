"""
branch L, round twenty three -- the REPAIRED marginal, with the sealed convexity as its gate.

The first marginal instrument was convicted: it differenced the UNEXCHANGED reader on a grid
whose first node sat exactly on the critical line, so its first bin was minus infinity by
construction and every other bin carried negative mass. K917 seals that the reader is midpoint
convex in its left edge, so a negative second difference contradicts a kernel-checked theorem.
That conviction is free and total, and it runs here before any reading is interpreted.

REPAIRS
  1. the grid nodes are OFFSET from the line, never on it;
  2. the height integral is SPLIT at every zero ordinate, as the exchanged evaluator does;
  3. the working precision is raised;
  4. D901 -- nonnegativity of every bin -- is asserted before the marginal is printed.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import _unwrapped_arg, _simpson, planted
from branchL_reflection_null import symmetric

def L_split(f, a, b, T, splits=(), dps=30, N=1600):
    mp.mp.dps = dps
    pts = [0] + sorted(s for s in splits if 0 < s < T) + [T]
    I1 = mp.quad(lambda t: mp.log(abs(f(mp.mpc(a, t)))), pts)
    I2 = mp.quad(lambda t: mp.log(abs(f(mp.mpc(b, t)))), [0, T])
    h = (b - a) / N
    sig = [b - i * h for i in range(N + 1)]
    arg0, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, 0)), sig)
    k = T / N
    _, accR, prevR = _unwrapped_arg(lambda t: f(mp.mpc(b, t)), [i * k for i in range(N + 1)])
    argT, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, T)), sig, accR, prevR)
    return float(I1 - I2 + _simpson(argT, h) - _simpson(arg0, h))

def marginal(f, b, T, splits=(), lo=0.5, n=16, N=1200, dps=30):
    """second differences on nodes OFFSET from the line by half a step."""
    h = (b - lo) / n
    nodes = [lo + (i + 0.5) * h for i in range(n + 1)]   # never exactly 1/2
    L = [L_split(f, x, b, T, splits, dps=dps, N=N) for x in nodes]
    return [(nodes[i], (L[i - 1] - 2 * L[i] + L[i + 1]) / (2 * math.pi * h))
            for i in range(1, n)]

def main():
    print(__doc__)
    b, T = 1.2, 20.0
    worlds = [
        ("ON-LINE   four zeros, all on the line",
         symmetric([(5.0, 0.0), (10.0, 0.0), (15.0, 0.0), (20.0, 0.0)]), (5, 10, 15, 20)),
        ("VIOLATION one pair at d = 0.20",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.0), (20.0, 0.0)]), (5, 10, 15, 20)),
        ("VIOLATION two pairs, d = 0.20 and d = 0.10",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.10), (20.0, 0.0)]), (5, 10, 15, 20)),
    ]
    verdicts = []
    for name, zs, sp in worlds:
        print()
        print(f"=== {name}")
        planted_beta = {}
        for z in zs:
            r = round(float(z.real), 6)
            if r > 0.5001:
                planted_beta[r] = planted_beta.get(r, 0) + 1
        print(f"    planted real parts right of the line : {planted_beta}")
        m = marginal(planted(zs), b, T, sp)
        worst = min(w for _, w in m)
        gate = "PASS" if worst > -1e-6 else "FAIL"
        print(f"    D901 GATE, most negative bin mass = {worst: .3e}  ->  {gate}")
        verdicts.append(gate)
        for x, w in m:
            if abs(w) > 1e-4:
                print(f"       a = {x: .5f}   mass = {w: .6f}")
        print(f"    total recovered mass : {sum(w for _, w in m): .6f}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18):")
    print(f"  D901 gate verdicts across the three worlds : {verdicts}")
    print("  FALSIFIER  MEASURE every bin mass against nonnegativity, which K917 forces.")
    print("             DEAD IF any world fails the gate.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if all(v == 'PASS' for v in verdicts) else 'KILLED'}")

if __name__ == "__main__":
    main()
