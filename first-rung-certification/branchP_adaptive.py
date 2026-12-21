"""
branch P, round seventy two -- THE FAILURE MODE IS THE DETECTOR.

BN218's named case: a panel on which the enclosure of the modulus straddles zero, where the
logarithm is unbounded and the rectangle rule has nothing to return.

The repair turns that failure into the mechanism. Bisect any straddling panel. If the modulus is
truly nonzero on it, the panel is compact and the modulus has a positive minimum, so bisection
separates it from zero in finitely many steps. If a zero of the function sits ON the contour,
bisection NEVER separates and the recursion hits its cap -- and on a contour whose abscissa lies
strictly right of the critical line, a zero on the contour is exactly what the target forbids.

So the instrument has three outcomes and all three are informative:
  ENCLOSED            a certified interval for the integral
  DEPTH_CAP at t      a zero of the function is localised on the contour, to the cap's width
  (never)             silence
"""
import sys
import mpmath as mp
from mpmath import iv
from branchP_certified_integral import enclosure

def panel_log_enclosure(b, t0, t1, depth, cap):
    """certified enclosure of int_{t0}^{t1} log|zeta(b+it)| dt, bisecting on straddle."""
    S = iv.mpc(iv.mpf([b, b]), iv.mpf([t0, t1]))
    val, bnd = enclosure(S)
    lo = abs(val) - bnd
    hi = abs(val) + bnd
    if lo.a > 0:
        w = iv.mpf([t1 - t0, t1 - t0])
        return iv.log(iv.mpf([lo.a, hi.b])) * w, None
    if depth >= cap:
        return None, (t0, t1)
    mid = (t0 + t1) / 2
    a1, f1 = panel_log_enclosure(b, t0, mid, depth + 1, cap)
    if f1 is not None:
        return None, f1
    a2, f2 = panel_log_enclosure(b, mid, t1, depth + 1, cap)
    if f2 is not None:
        return None, f2
    return a1 + a2, None

def run(b, T, K, cap=18):
    w = mp.mpf(T) / K
    acc = iv.mpf([0, 0])
    for i in range(K):
        part, fail = panel_log_enclosure(b, float(w * i), float(w * (i + 1)), 0, cap)
        if fail is not None:
            return None, fail
        acc += part
    return acc, None

def main():
    print(__doc__)
    print(f"{'abscissa':>9} {'T':>6} {'panels':>7}   outcome")
    for b, T, K in ((2.0, 5.0, 20), (0.75, 5.0, 20), (0.75, 16.0, 32), (0.5, 16.0, 32)):
        acc, fail = run(b, T, K)
        if acc is None:
            print(f"{b:9.2f} {T:6.1f} {K:7d}   DEPTH_CAP, a zero of the function is on the "
                  f"contour in [{fail[0]:.6f}, {fail[1]:.6f}]")
        else:
            lo = mp.nstr(mp.mpf(acc.a), 10); hi = mp.nstr(mp.mpf(acc.b), 10)
            ref = mp.quad(lambda t: mp.log(abs(mp.zeta(mp.mpc(b, t)))), [0, T])
            ok = 'YES' if acc.a <= ref <= acc.b else 'NO'
            print(f"{b:9.2f} {T:6.1f} {K:7d}   ENCLOSED [{lo}, {hi}]  contains quad: {ok}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18): which outcome each abscissa returns, and where")
    print("the cap fires.")
    print()
    print("  FALSIFIER  MEASURE the outcome at the abscissa ON the line, where the first zero")
    print("             sits at height 14.1347.")
    print("             DEAD IF the instrument returns an enclosure there, since it would then")
    print("             be enclosing the logarithm of something that vanishes on its contour.")

if __name__ == "__main__":
    main()
