from __future__ import annotations
import math

def exact_scales(gamma: float, d: float):
    A = gamma*gamma + (0.5-d)**2
    B = gamma*gamma + (0.5+d)**2
    R = math.sqrt(B/A)
    logR = math.log(R)
    w = 1.0/(A*B)
    ne = 1.0/logR
    nunit = math.log(A*B)/logR
    return A,B,R,logR,w,ne,nunit

def main():
    print("RECIPROCAL / LI RESOLUTION VERIFIER")
    cases=[
        (14.134725,0.25),
        (14.134725,0.10),
        (100.0,0.10),
        (1000.0,0.10),
    ]
    ok=True
    for gamma,d in cases:
        A,B,R,lr,w,ne,nu=exact_scales(gamma,d)
        exact=R*R
        formula=B/A
        loglo=d/B
        loghi=d/A
        nelo=A/d
        nehi=B/d
        nulo=A*math.log(A*B)/d
        nuhi=B*math.log(A*B)/d
        local=(abs(exact-formula)<1e-14 and loglo<=lr<=loghi and nelo<=ne<=nehi and nulo<=nu<=nuhi)
        ok &= local
        print(f"gamma={gamma:.6f} d={d:.3f} logR={lr:.12e} ne={ne:.6f} nunit={nu:.6f} bounds={'PASS' if local else 'FAIL'}")

    # Asymptotic ratio should approach 1.
    for gamma,d in [(1e3,.1),(1e4,.1),(1e5,.1)]:
        *_,ne,nu=exact_scales(gamma,d)
        r1=ne/(gamma*gamma/d)
        r2=nu/(4*gamma*gamma*math.log(gamma)/d)
        print(f"asymptotic gamma={gamma:.0f} ne_ratio={r1:.12f} nunit_ratio={r2:.12f}")

    # Quartet identity check.
    R=1.07; theta=.31; n=17
    z=R*complex(math.cos(theta), math.sin(theta))
    direct=z**n+z.conjugate()**n+z**(-n)+z.conjugate()**(-n)
    closed=2*(R**n+R**(-n))*math.cos(n*theta)
    qerr=abs(direct-closed)
    print("quartet_identity_error", f"{qerr:.3e}")
    ok &= qerr < 1e-12

    print("VERDICT", "PASS" if ok else "FAIL")
    if not ok:
        raise SystemExit(1)

if __name__ == '__main__':
    main()
