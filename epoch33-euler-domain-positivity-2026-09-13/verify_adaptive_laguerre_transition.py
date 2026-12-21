#!/usr/bin/env python3
"""Numerical receipt for ADAPTIVE-LAGUERRE-PRIME-PHASE-TRANSITION.md.

This is a floating-point asymptotic sanity check, not the proof.
The theorem's tail bound follows from the exact Cauchy estimate in the note.
"""
import math
import mpmath as mp

mp.mp.dps = 80

def predicted_rate(tau: float, q: float) -> float:
    if q <= 2.0 * tau:
        return 0.0
    eta = 2.0 * math.acosh(math.sqrt(q / (2.0 * tau)))
    return tau * (eta - math.sinh(eta))

def measured_rate(c: int, tau: float, m: int) -> float:
    n = int(round(tau * c))
    q = mp.log(m)
    val = mp.e**(-c*q) * ((-1)**n) * mp.laguerre(n, -1, 2*c*q)
    return float(mp.log(abs(val)) / c)

def main():
    tau = 4.0
    print(f"tau={tau:.1f}; transition log(m)=2*tau={2*tau:.6f}; m*=e^(2tau)={math.exp(2*tau):.6f}")
    print("m       log(m)      pred_rate      rate(c=20)    rate(c=40)    rate(c=80)")
    for m in (2, 100, 2000, 3000, 5000, 10000):
        q = math.log(m)
        pred = predicted_rate(tau, q)
        rates = [measured_rate(c, tau, m) for c in (20, 40, 80)]
        print(f"{m:<7d} {q:10.6f} {pred:13.9f} " + " ".join(f"{r:13.9f}" for r in rates))

    # Exact algebraic saddle check at one exterior point.
    m = 10000
    q = math.log(m)
    eta = 2.0 * math.acosh(math.sqrt(q/(2*tau)))
    r = math.exp(-eta)
    stationarity = 2*q*r/(1+r)**2
    exponent = q*(r-1)/(r+1) - tau*math.log(r)
    print("\nexterior saddle check (m=10000):")
    print(f"eta={eta:.12f}")
    print(f"r={r:.12f}")
    print(f"2*q*r/(1+r)^2={stationarity:.12f} (target tau={tau})")
    print(f"Cauchy exponent={exponent:.12f}")
    print(f"predicted tau*(eta-sinh eta)={predicted_rate(tau,q):.12f}")

if __name__ == "__main__":
    main()
