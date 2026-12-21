"""
branch L, round thirteen -- the WINDOWED aggregate.

Q(T) sums the squared displacement over every zero below T. Differentiating it pointwise is
useless: Q is a step function, so its derivative vanishes almost everywhere in BOTH worlds
and the whole violation sits in a spike. The right localization is therefore not the
derivative but the WINDOW:

    Q(T1, T2) = sum over zeros with T1 < gamma < T2 of (beta - 1/2)^2

obtained from the same exchanged double integral over the rectangle t in [T1, T2] instead of
[0, T]. It is exact, it reads only the zeros in the window, and it turns one global statement
into a sequence of independent local ones, each falsifiable on its own.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import _unwrapped_arg, _simpson, planted
from branchL_reflection_null import symmetric

def Q_window(f, b, T1, T2, splits=(), dps=25, N=1200):
    """(2/pi) * int_{1/2}^{b} L(a; T1, T2) da over the rectangle t in [T1, T2]."""
    mp.mp.dps = dps
    half = mp.mpf(1) / 2

    def inner(t):
        return mp.quad(lambda a: mp.log(abs(f(mp.mpc(a, t)))), [half, b])

    pts = [T1] + sorted(s for s in splits if T1 < s < T2) + [T2]
    outer = mp.quad(inner, pts)
    Ib = mp.quad(lambda t: mp.log(abs(f(mp.mpc(b, t)))), [T1, T2])

    h = (b - 0.5) / N
    sig = [b - i * h for i in range(N + 1)]
    # one continuous branch around the whole boundary: bottom edge at T1, right edge up,
    # top edge at T2.
    arg1, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, T1)), sig)
    k = (T2 - T1) / N
    _, accR, prevR = _unwrapped_arg(lambda t: f(mp.mpc(b, t)), [T1 + i * k for i in range(N + 1)])
    arg2, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, T2)), sig, accR, prevR)
    w2 = [(sig[i] - 0.5) * arg2[i] for i in range(N + 1)]
    w1 = [(sig[i] - 0.5) * arg1[i] for i in range(N + 1)]
    A = _simpson(w2, h) - _simpson(w1, h)
    return float(2 / mp.pi * (outer - (b - half) * Ib + A))

def truth(zs, T1, T2):
    return sum((float(z.real) - 0.5) ** 2 for z in zs if T1 < float(z.imag) < T2)

def main():
    print(__doc__)
    b = 1.2
    world = symmetric([(5.0, 0.0), (10.0, 0.20), (15.0, 0.0), (17.0, 0.05), (20.0, 0.0)])
    ords = (5.0, 10.0, 15.0, 17.0, 20.0)
    f = planted(world)
    print("planted world: on-line at 5, 15, 20;  d = 0.20 pair at 10;  d = 0.05 pair at 17")
    print()
    print(f"{'window':>16}  {'Q(window)':>16}  {'truth':>13}  {'error':>10}")
    wins = [(1.0, 8.0), (8.0, 12.0), (12.0, 16.0), (16.0, 18.0), (18.0, 22.0), (1.0, 22.0)]
    rows = []
    for T1, T2 in wins:
        q = Q_window(f, b, T1, T2, splits=ords)
        t = truth(world, T1, T2)
        rows.append((T1, T2, q, t))
        print(f"{f'[{T1}, {T2}]':>16}  {q: 16.11f}  {t: 13.10f}  {q-t: 10.2e}")

    empty = [r for r in rows if r[3] == 0.0]
    loaded = [r for r in rows if r[3] > 0.0]
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    print(f"  largest reading on a window containing NO off-line zero : {max(abs(r[2]) for r in empty): .3e}")
    print(f"  smallest reading on a window that DOES contain one      : {min(r[2] for r in loaded): .10f}")
    print(f"  additivity check, sum of the four disjoint windows       : {sum(r[2] for r in rows[:5]): .11f}")
    print(f"  the same read as one window [1, 22]                      : {rows[5][2]: .11f}")
    sel = min(r[2] for r in loaded) / max(abs(r[2]) for r in empty)
    print(f"  SELECTIVITY, window level                                : {sel:.3e}")
    print()
    print("  FALSIFIER  MEASURE the empty-window readings against the smallest loaded one.")
    print("             DEAD IF the ratio is at or below 1.5, or if the disjoint windows fail")
    print("             to add to the single wide window within the empty-window scale.")
    resid = abs(sum(r[2] for r in rows[:5]) - rows[5][2])
    tol = 10 * max(abs(r[2]) for r in empty)
    # SA18: the verdict is uninterpretable unless the discriminating quantity is PRINTED.
    # The first run of this file printed neither the residual nor the tolerance and returned
    # KILLED, which could not be attributed to the instrument or to the threshold.
    print(f"  additivity residual : {resid: .3e}")
    print(f"  tolerance in force  : {tol: .3e}")
    add_ok = resid < tol
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if sel > 1.5 and add_ok else 'KILLED'}")

if __name__ == "__main__":
    main()
