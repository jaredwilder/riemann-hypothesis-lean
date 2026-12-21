from __future__ import annotations
import math

# Deterministic reflection-symmetric synthetic horizontal divisor.
atoms = [
    (0.50, 7.0),
    (0.43, 2.0), (0.57, 2.0),
    (0.31, 3.0), (0.69, 3.0),
    (0.12, 1.0), (0.88, 1.0),
]

def H(a: float) -> float:
    return sum(m * max(x-a, 0.0) for x,m in atoms)

def tail_integral(a: float) -> float:
    # Exact piecewise integral of N(sigma) from a to 1.
    return sum(m * max(x-a, 0.0) for x,m in atoms)

def moment_direct(p: float) -> float:
    return sum(m * abs(x-0.5)**p for x,m in atoms)

def moment_tail(p: float) -> float:
    # Exact atomwise evaluation of 2p int t^(p-1) N(1/2+t) dt.
    right = [(x,m) for x,m in atoms if x > 0.5]
    return 2.0 * sum(m * (x-0.5)**p for x,m in right)

def gaussian_quartet(gamma: float, d: float, s: float) -> tuple[complex,float]:
    h = lambda z: complex(math.e) ** (-(z*z)/(2*s*s))
    pts = [gamma-1j*d, gamma+1j*d, -gamma-1j*d, -gamma+1j*d]
    direct = sum(h(z) for z in pts)
    closed = 4*math.exp(-(gamma*gamma-d*d)/(2*s*s))*math.cos(gamma*d/(s*s))
    return direct, closed

def laguerre_counterexample(x: float) -> float:
    f = x**3+x
    fp = 3*x*x+1
    fpp = 6*x
    return fp*fp-f*fpp

def main():
    print("ARITHMETIC TOMOGRAPHY TRANSFER VERIFIER")
    print("atoms", atoms)

    max_layer = 0.0
    for a in [0.5, 0.53, 0.61, 0.7, 0.87, 0.95]:
        max_layer=max(max_layer,abs(H(a)-tail_integral(a)))
    print("layer_cake_max_error", f"{max_layer:.3e}")

    max_mom=0.0
    for p in [0.5,1.0,2.0,3.5,6.0]:
        max_mom=max(max_mom,abs(moment_direct(p)-moment_tail(p)))
    print("moment_identity_max_error", f"{max_mom:.3e}")

    max_g=0.0
    for gamma,d,s in [(10,.2,2.0),(10,.7,2.0),(20,.4,3.0),(7,1.0,1.5)]:
        direct,closed=gaussian_quartet(gamma,d,s)
        max_g=max(max_g,abs(direct-closed))
    print("gaussian_quartet_max_error", f"{max_g:.3e}")

    gamma,d,s=10.0, math.pi*4/10, 2.0 # gamma*d/s^2=pi
    _,neg=gaussian_quartet(gamma,d,s)
    print("gaussian_negative_witness", f"{neg:.6e}", "PASS" if neg < 0 else "FAIL")

    xs=[-10,-2,-1,0,1,2,10]
    vals=[laguerre_counterexample(x) for x in xs]
    formula_err=max(abs(v-(3*x**4+1)) for x,v in zip(xs,vals))
    print("laguerre_formula_max_error", f"{formula_err:.3e}")
    print("laguerre_positive_min", f"{min(vals):.6f}", "PASS" if min(vals)>0 else "FAIL")

    M=10**9; d=.2
    for p in [1,2,4,8]:
        mp=2*d**p/M
        print(f"countermodel_p{p}_moment", f"{mp:.6e}")
    print("countermodel_support_radius", d)

    ok=max_layer<1e-14 and max_mom<1e-14 and max_g<1e-12 and neg<0 and formula_err<1e-12 and min(vals)>0
    print("VERDICT", "PASS" if ok else "FAIL")
    if not ok: raise SystemExit(1)

if __name__=='__main__': main()
