"""OB22: enumerate ANALYTIC quantities at a point and screen each for (a) finite-valuedness
and (b) separation of on-line from off-line -- BOTH arms controlled, truth computed.

A model is required where "off-line" points exist: use a finite product with a genuine conjugate
pair, so the off-line points are actual zeros of an actual function.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=30
half=mpf(1)/2
# model function with zeros: three ON the line (Re=1/2) and one conjugate pair OFF it
on_g=[mpf(1),mpf(2),mpf(3)]
d=mpf('0.1')
roots=[mpc(half,g) for g in on_g]+[mpc(half,-g) for g in on_g]+[mpc(half+d,mpf(4)),mpc(half-d,mpf(4)),mpc(half+d,-mpf(4)),mpc(half-d,-mpf(4))]
def H(z):
    p=mpc(1)
    for r in roots: p*=(z-r)
    return p
def Hp(z):
    s=mpc(0)
    for i in range(len(roots)):
        t=mpc(1)
        for j in range(len(roots)):
            if j!=i: t*=(z-roots[j])
        s+=t
    return s
def Hpp(z):
    s=mpc(0)
    for i in range(len(roots)):
        for k in range(len(roots)):
            if k==i: continue
            t=mpc(1)
            for j in range(len(roots)):
                if j!=i and j!=k: t*=(z-roots[j])
            s+=t
    return s
ON=[mpc(half,g) for g in on_g]
OFF=[mpc(half+d,mpf(4)),mpc(half-d,mpf(4))]
def mult(z):
    return 1 if abs(Hp(z))>mpf(10)**-20 else 2
def ratio(z):
    return Hpp(z)/Hp(z)
def refl(z):
    return abs(H(1-mp.conj(z)))
def argHp(z):
    return mp.arg(Hp(z))
cands=[("local multiplicity", lambda z: mult(z), True),
       ("H''/H' at the zero",  lambda z: ratio(z), False),
       ("|H(1-conj z)|",       lambda z: refl(z), False),
       ("arg H'(z) sign",      lambda z: 1 if argHp(z)>0 else -1, True)]
print("   ANALYTIC invariants: finite-valued? separates? reads Re(z)?   (both arms controlled)")
print("      invariant                on-line values                     off-line values                   fin  sep")
for nm,f,fin in cands:
    vo=[f(z) for z in ON]; vf=[f(z) for z in OFF]
    so=sorted({nstr(v,6) if not isinstance(v,int) else str(v) for v in vo})
    sf=sorted({nstr(v,6) if not isinstance(v,int) else str(v) for v in vf})
    sep = not (set(sf) <= set(so))
    print("      %-24s %-34s %-33s %-4s %s"%(nm,",".join(so)[:33],",".join(sf)[:32],"yes" if fin else "NO","YES" if sep else "no"),flush=True)
print()
print("   READING: a FINITE-valued invariant that SEPARATES and does not read Re(z) would be the")
print("   escape's instance. A continuous one cannot quotient a family into finitely many classes.")
print()
print("DONE",flush=True)
