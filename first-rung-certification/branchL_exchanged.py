"""
branch L, round six -- the EXCHANGED aggregate. R903.

The first implementation of the aggregate sampled the reader at nine left edges, the first
of them one ten thousandth from a line the on-line zeros sit on, so its innermost logarithm
integral was evaluated beside a singularity and the on-line worlds read 3.72e-2 where the
identity forces exactly 0.

Exchange the order of integration. With
    L(a,T) = I(a) - I(b) + A_T(a) - A_0(a),
    I(x)   = int_0^T log|f(x+it)| dt,
    A_y(a) = int_a^b arg f(sigma + i y) d sigma,
the edge integral becomes, using int_{1/2}^b int_a^b g = int_{1/2}^b (sigma - 1/2) g,

    int_{1/2}^b L(a,T) da
        = int_0^T [ int_{1/2}^b log|f(a+it)| da ] dt
          - (b - 1/2) * I(b)
          + int_{1/2}^b (sigma - 1/2) * ( arg f(sigma+iT) - arg f(sigma) ) d sigma

and Q = (2/pi) times that. The singular direction is now the INNER variable and the
singularity is an integrable endpoint one, met only where a zero ordinate equals the outer
variable -- a set of measure zero. The left edge can therefore start at exactly 1/2.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import _unwrapped_arg, _simpson
from branchL_reflection_null import symmetric
from branchL_littlewood_instrument import planted

def Q_exchanged(f, b, T, splits=(), dps=25, N=1600):
    mp.mp.dps = dps
    half = mp.mpf(1) / 2

    def inner(t):
        return mp.quad(lambda a: mp.log(abs(f(mp.mpc(a, t)))), [half, b])

    pts = [0] + sorted(s for s in splits if 0 < s < T) + [T]
    outer = mp.quad(inner, pts)
    Ib = mp.quad(lambda t: mp.log(abs(f(mp.mpc(b, t)))), [0, T])

    h = (b - 0.5) / N
    sig = [b - i * h for i in range(N + 1)]
    arg0, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, 0)), sig)
    k = T / N
    _, accR, prevR = _unwrapped_arg(lambda t: f(mp.mpc(b, t)), [i * k for i in range(N + 1)])
    argT, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, T)), sig, accR, prevR)
    wT = [(sig[i] - 0.5) * argT[i] for i in range(N + 1)]
    w0 = [(sig[i] - 0.5) * arg0[i] for i in range(N + 1)]
    A = _simpson(wT, h) - _simpson(w0, h)

    return float(2 / mp.pi * (outer - (b - half) * Ib + A))

def truth(zs):
    return sum((float(z.real) - 0.5) ** 2 for z in zs)

def main():
    print(__doc__)
    b, T = 1.2, 20.0
    cases = [
        ("NULL       on-line at gamma = 5, 10, 15, 20",
         symmetric([(5.0, 0.0), (10.0, 0.0), (15.0, 0.0), (20.0, 0.0)]), (5, 10, 15, 20)),
        ("NULL_REARR on-line at gamma = 3, 8, 12, 18",
         symmetric([(3.0, 0.0), (8.0, 0.0), (12.0, 0.0), (18.0, 0.0)]), (3, 8, 12, 18)),
        ("VIOLATION  pair d = 0.20 at gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.0), (20.0, 0.0)]), (5, 10, 15, 20)),
        ("VIOLATION  pair d = 0.20 at gamma = 17",
         symmetric([(5.0, 0.0), (17.0, 0.20), (15.0, 0.0), (20.0, 0.0)]), (5, 15, 17, 20)),
        ("VIOLATION  pair d = 0.05 at gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.05), (15.0, 0.0), (20.0, 0.0)]), (5, 10, 15, 20)),
        ("VIOLATION  pair d = 0.01 at gamma = 10",
         symmetric([(5.0, 0.0), (10.0, 0.01), (15.0, 0.0), (20.0, 0.0)]), (5, 10, 15, 20)),
    ]
    w = max(len(c[0]) for c in cases)
    print(f"{'case'.ljust(w)}   {'Q(exchanged)':>15}   {'truth':>13}   {'error':>10}")
    vals = []
    for name, zs, sp in cases:
        q = Q_exchanged(planted(zs), b, T, splits=sp)
        vals.append(q)
        tr = truth(zs)
        print(f"{name.ljust(w)}   {q: 15.10f}   {tr: 13.10f}   {q-tr: 10.2e}")

    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    spread = abs(vals[0] - vals[1])
    null = (vals[0] + vals[1]) / 2
    print(f"  null spread over the two on-line worlds : {spread: .3e}")
    print(f"  previous implementation's null spread   :  3.716e-02")
    print(f"  d=0.20 above null : {vals[2]-null: .10f}   truth 0.0800000000")
    print(f"  d=0.05 above null : {vals[4]-null: .10f}   truth 0.0050000000")
    print(f"  d=0.01 above null : {vals[5]-null: .10f}   truth 0.0002000000")
    print(f"  height spread of the d=0.20 reading : {abs(vals[2]-vals[3]): .3e}")
    sel = abs(vals[5] - null) / spread if spread else float("inf")
    print(f"  SELECTIVITY at d = 0.01 : {sel:.3e}")
    print("  BN211 threshold to beat: 1.5")
    print()
    print("  FALSIFIER  MEASURE the null spread against the d=0.01 signal.")
    print("             DEAD IF the ratio is at or below 1.5.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if sel > 1.5 else 'KILLED'}")

if __name__ == "__main__":
    main()
