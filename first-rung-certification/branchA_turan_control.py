"""BN77: an input that is NOT a function of the root configuration.

Every quantity so far was built from the roots. The object's OTHER description is its
COEFFICIENTS -- the moments of the heat kernel, which are integrals of an explicit function and
know nothing about where the roots are.

The classical bridge from coefficients to root reality is TOTAL POSITIVITY / the Turan
inequalities:  a_k^2 - a_{k-1} a_{k+1} >= 0 is NECESSARY for all-real zeros, and the higher
(Laguerre / Jensen) inequalities strengthen it.

That is a NON-CONFIGURATIONAL input: computed from coefficients, tested against root reality.
The campaign's epoch-22 branch C killed a determinant criterion for INSUFFICIENCY. Turan is
different: it is claimed only as NECESSARY, which is all a CONTRADICTION argument needs -- if the
flow ever violated Turan, the zeros would provably not all be real.

MEASURE: do the Turan quantities evolve under the flow with a sign the campaign can use? Test on
finite configs where root reality is known exactly.
"""
from mpmath import mp, mpf, nstr
import random
mp.dps=30
def coeffs(z):
    # H(x) = prod (x - z_j) -> elementary symmetric, a_k = e_k up to sign
    c=[mpf(1)]
    for r in z:
        c=[c[i]-(r*c[i-1] if i>=1 else 0) for i in range(len(c))]+[-r*c[-1]]
    return c[::-1]   # a_0 .. a_n
def turan(a):
    return [a[k]**2-a[k-1]*a[k+1] for k in range(1,len(a)-1)]
def drift(z):
    n=len(z)
    return [sum(2/(z[k]-z[j]) for j in range(n) if j!=k) for k in range(n)]
def step(z,h):
    k1=drift(z); z2=[z[i]+h/2*k1[i] for i in range(len(z))]
    k2=drift(z2); z3=[z[i]+h/2*k2[i] for i in range(len(z))]
    k3=drift(z3); z4=[z[i]+h*k3[i] for i in range(len(z))]
    k4=drift(z4)
    return sorted(z[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(len(z)))
print("   Turan quantities on ALL-REAL configurations, and their sign under the flow")
print("      cfg  min Turan at t=0   min Turan forward   min Turan backward   all >=0?")
for seed in range(6):
    random.seed(seed); n=6
    z=sorted(mpf(random.uniform(0,10)) for _ in range(n))
    t0=min(turan(coeffs(z)))
    zf=z
    for _ in range(50): zf=step(zf,mpf('0.002'))
    tf=min(turan(coeffs(zf)))
    zb=z
    for _ in range(50): zb=step(zb,mpf('-0.002'))
    tb=min(turan(coeffs(zb)))
    ok = (t0>=0 and tf>=0 and tb>=0)
    print("      %-4d %-18s %-19s %-20s %s"%(seed,nstr(t0,8),nstr(tf,8),nstr(tb,8),"yes" if ok else "NO"),flush=True)
print()
print("   CONTROL: a configuration with a COMPLEX pair (roots not all real) -- Turan must be")
print("   able to detect it, or the criterion is useless here")
for d in ('0.5','1.0','2.0'):
    random.seed(11); n=6
    z=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
    from mpmath import mpc
    c=mpc(5,mpf(d))
    # build coefficients directly from mixed roots
    rts=[mpf(x) for x in z]+[c,mp.conj(c)]
    cc=[mpf(1)]
    for r in rts:
        cc=[cc[i]-(r*cc[i-1] if i>=1 else 0) for i in range(len(cc))]+[-r*cc[-1]]
    a=[mp.re(x) for x in cc[::-1]]
    tq=turan(a)
    print("      imag part %-6s  min Turan = %-18s  detects? %s"%(d,nstr(min(tq),8),"YES" if min(tq)<0 else "no"),flush=True)
print()
print("DONE",flush=True)
