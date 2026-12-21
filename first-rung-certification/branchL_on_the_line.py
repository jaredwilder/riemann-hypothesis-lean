"""
branch L, round forty five -- THE READER PLACED ON THE LINE ITSELF.

Every reading of this branch kept its left edge strictly right of the line, because that is
where the identity is clean. The edge AT the line was never measured, and it is the sharpest
single reading available:

    L(1/2, T) = 2*pi * sum_{beta > 1/2, gamma < T} (beta - 1/2)
              = pi * sum_{gamma < T} |beta - 1/2|            (by the reflection pairing)

which is zero if and only if every zero below T lies on the line. One number, one reading, no
family and no limit -- the first absolute moment, where the first signed moment is identically
zero (K904) and the second is the aggregate of round five.

The integrand has an integrable logarithmic singularity at every zero ordinate, so the height
integral is split at each of them. The zeros sit ON the contour, which is exactly the
precondition every earlier instrument of this branch was built to avoid, so the first thing
this file prints is what that does to the reading.
"""
import math
import mpmath as mp
from branchL_littlewood_instrument import _unwrapped_arg, _simpson

ORD = [14.134725142, 21.022039639, 25.010857580, 30.424876126, 32.935061588,
       37.586178159, 40.918719012, 43.327073281, 48.005150881, 49.773832478,
       52.970321478, 56.446247697, 59.347044003, 60.831778525, 65.112544048,
       67.079810529, 69.546401711, 72.067157674, 75.704690699, 77.144840069]

def L_on_line(f, a, b, T, splits, dps=30, N=1600):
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

def main():
    f = lambda s: (s - 1) * mp.zeta(s)
    print(__doc__)
    print(f"{'T':>8} {'zeros<T':>8} {'L(1/2,T)':>18} {'target predicts':>16} {'log T':>10}")
    rows = []
    for T in (20.0, 30.0, 40.0, 50.0, 60.0, 70.0):
        sp = tuple(g for g in ORD if g < T)
        v = L_on_line(f, 0.5, 1.2, T, sp)
        rows.append((T, len(sp), v))
        print(f"{T:8.1f} {len(sp):8d} {v: 18.12f} {0.0:16.1f} {math.log(T):10.4f}")
    print()
    print("DISCRIMINATING QUANTITY (law SA18), printed before any interpretation:")
    worst = max(abs(v) for _, _, v in rows)
    print(f"  largest absolute reading over the sweep : {worst: .3e}")
    print(f"  the same quantity read one hundredth right of the line at T=30 (round three) : 3.446e-02")
    print()
    print("  FALSIFIER  MEASURE the reading at every height.")
    print("             DEAD IF any reading is NEGATIVE beyond the instrument scale, since the")
    print("             quantity is pi times a sum of absolute values and cannot be negative.")
    neg = [r for r in rows if r[2] < -1e-6]
    print(f"  FALSIFIER_VERDICT {'SURVIVED' if not neg else 'KILLED'}")
    print()
    print("  READS_AS a THRESHOLD and never a verdict: every height here is inside the verified")
    print("  region, so a reading of zero is a calibration of an instrument whose contour now")
    print("  passes through the zeros themselves.")

if __name__ == "__main__":
    main()
