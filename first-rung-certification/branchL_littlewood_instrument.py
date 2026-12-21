"""
branch L -- the aggregate reader BN211 asks for, and its FIRST test is the null world (law SC42).

INSTRUMENT  L(a,T)[f] := Littlewood functional
    L = I1 - I2 + A1 - A0
      I1 = int_0^T log|f(a+it)| dt
      I2 = int_0^T log|f(b+it)| dt
      A1 = int_a^b arg f(sigma+iT) d sigma      (continuous branch, anchored at sigma=b)
      A0 = int_a^b arg f(sigma)    d sigma      (continuous branch, anchored at sigma=b)

Littlewood's lemma:  L = 2*pi * sum_{rho=beta+i gamma, a<beta<b, 0<gamma<T} (beta - a).

The property this branch exists to test, BEFORE any height or audit work:
  NULL WORLD  (every zero on the line beta = 1/2, ordinates arbitrary) -> L is CONSTANT
              in the ordinates. Rearrangement along the line moves nothing.
  VIOLATION   (one zero displaced to beta = 1/2 + d) -> L moves by exactly 2*pi*d.

Calibration is done on SYNTHETIC f with PLANTED zeros, where truth is known exactly,
before the instrument is ever pointed at zeta.
"""
import mpmath as mp
import math

mp.mp.dps = 25

def _unwrapped_arg(g, zs, start_acc=0.0, start_prev=None):
    """continuous branch of arg g along the sample path zs.

    start_prev/start_acc carry the branch in from a previous leg of the SAME boundary
    walk. Anchoring two legs independently at their own principal values is the bug that
    made the first version of this instrument miss its own calibration by 15.1 per zero:
    Littlewood's arg is defined by CONTINUOUS VARIATION ALONG THE WHOLE BOUNDARY, and the
    winding along the right edge is exactly the dropped term.
    """
    out = []
    prev = start_prev
    acc = start_acc
    for z in zs:
        a = float(mp.arg(g(z)))
        if prev is not None:
            d = a - prev
            while d > math.pi:
                d -= 2 * math.pi
                acc -= 2 * math.pi
            while d < -math.pi:
                d += 2 * math.pi
                acc += 2 * math.pi
        prev = a
        out.append(a + acc)
    return out, acc, prev


def _simpson(vals, h):
    n = len(vals) - 1
    assert n % 2 == 0
    s = vals[0] + vals[-1]
    for i in range(1, n):
        s += (4 if i % 2 else 2) * vals[i]
    return s * h / 3.0

def littlewood(f, a, b, T, N=2400, M=2400):
    I1 = float(mp.quad(lambda t: mp.log(abs(f(mp.mpc(a, t)))), [0, T]))
    I2 = float(mp.quad(lambda t: mp.log(abs(f(mp.mpc(b, t)))), [0, T]))
    h = (b - a) / N
    sig = [b - i * h for i in range(N + 1)]
    # leg 1: bottom edge, sigma from b down to a, at t = 0. Anchor: principal at (b, 0).
    arg0, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, 0)), sig)
    # leg 2: right edge, t from 0 up to T at sigma = b, carrying the SAME branch.
    k = T / M
    ts = [i * k for i in range(M + 1)]
    _, accR, prevR = _unwrapped_arg(lambda t: f(mp.mpc(b, t)), ts)
    # leg 3: top edge, sigma from b down to a at t = T, anchored by leg 2's endpoint.
    argT, _, _ = _unwrapped_arg(lambda s: f(mp.mpc(s, T)), sig, accR, prevR)
    # samples v_i sit at sigma_i = b - i*h, so Simpson with spacing h integrates the
    # substituted variable u = b - sigma over [0, b-a] -- which IS +int_a^b, not its
    # negative. The first version negated it and missed calibration by 15.1 per zero.
    A1 = _simpson(argT, h)
    A0 = _simpson(arg0, h)
    return I1 - I2 + A1 - A0


def planted(zeros):
    def f(s):
        p = mp.mpf(1)
        for z in zeros:
            p *= (s - z)
        return p
    return f

def main():
    a, b, T = 0.4, 3.0, 20.0
    rows = []
    cases = [
        ("NULL          one on-line zero at 1/2 + 10i", [mp.mpc(0.5, 10.0)]),
        ("NULL(REARR)   same zero moved along the line to 1/2 + 13i", [mp.mpc(0.5, 13.0)]),
        ("NULL(REARR)   same zero moved along the line to 1/2 + 3i", [mp.mpc(0.5, 3.0)]),
        ("NULL(PAIR)    two on-line zeros, 1/2+4i and 1/2+16i", [mp.mpc(0.5, 4.0), mp.mpc(0.5, 16.0)]),
        ("NULL(PAIR')   same two, rearranged to 1/2+7i and 1/2+9i", [mp.mpc(0.5, 7.0), mp.mpc(0.5, 9.0)]),
        ("VIOLATION d=0.05  zero at 0.55 + 10i", [mp.mpc(0.55, 10.0)]),
        ("VIOLATION d=0.20  zero at 0.70 + 10i", [mp.mpc(0.70, 10.0)]),
        ("VIOLATION d=0.20 at a DIFFERENT height 0.70 + 3i", [mp.mpc(0.70, 3.0)]),
        ("VIOLATION d=0.20 at a DIFFERENT height 0.70 + 17i", [mp.mpc(0.70, 17.0)]),
    ]
    for name, zs in cases:
        L = littlewood(planted(zs), a, b, T)
        truth = 2 * math.pi * sum(float(z.real) - a for z in zs if a < float(z.real) < b)
        rows.append((name, L, truth, L - truth))
    w = max(len(r[0]) for r in rows)
    print(f"{'case'.ljust(w)}   L(measured)      2pi*sum(beta-a)   error")
    for name, L, truth, e in rows:
        print(f"{name.ljust(w)}   {L: 14.9f}   {truth: 14.9f}   {e: .2e}")

    print()
    print("DISCRIMINATING QUANTITY, printed before any interpretation (law SA18):")
    # LIKE FOR LIKE. The null spread is taken across configurations with the SAME zero
    # count; pooling the 1-zero and 2-zero rows measures the zero count, not the null.
    singles = [rows[k][1] for k in (0, 1, 2)]
    pairs = [rows[k][1] for k in (3, 4)]
    s_spread = max(singles) - min(singles)
    p_spread = max(pairs) - min(pairs)
    base = sum(singles) / 3.0
    print(f"  null spread, 3 on-line 1-zero configurations : {s_spread: .3e}")
    print(f"  null spread, 2 on-line 2-zero configurations : {p_spread: .3e}")
    print(f"  violation d=0.05 minus null mean             : {rows[5][1]-base: .9f}   (2*pi*0.05 = {2*math.pi*0.05:.9f})")
    print(f"  violation d=0.20 minus null mean             : {rows[6][1]-base: .9f}   (2*pi*0.20 = {2*math.pi*0.20:.9f})")
    print(f"  same d=0.20 at gamma= 3 minus null mean      : {rows[7][1]-base: .9f}")
    print(f"  same d=0.20 at gamma=17 minus null mean      : {rows[8][1]-base: .9f}")
    print(f"  height spread of the d=0.20 reading          : {max(rows[6][1],rows[7][1],rows[8][1])-min(rows[6][1],rows[7][1],rows[8][1]): .3e}")
    print()
    sel = abs(rows[5][1] - base) / s_spread
    print(f"  SELECTIVITY (smallest violation / null spread) = {sel:.3e}")
    print("  BN211 threshold to beat: 1.5")
    print()
    print("  FALSIFIER  MEASURE the null spread against the d=0.05 signal.")
    print("             DEAD IF the ratio is at or below 1.5, or if the d=0.20 reading")
    print("             moves with gamma by more than the null spread.")
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if sel > 1.5 else 'KILLED'}")
    print("  NOTE the null spread here is QUADRATURE ERROR, not an instrument floor:")
    print("       the on-line value is exactly 2*pi*sum(1/2 - a) by Littlewood, independent")
    print("       of every ordinate. Raising N and M shrinks it. This is therefore an")
    print("       UPPER BOUND on the null, and the selectivity is a LOWER BOUND.")

if __name__ == "__main__":
    main()
