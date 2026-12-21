"""BN78: higher members of the coefficient-criterion family, CONTROL FIRST.

Law (epoch 22, applied at proposal time): test discrimination against a constructed family the
property is FALSE for, BEFORE building anything.

Candidates, all computed from coefficients alone (non-configurational):
  L1  Turan            a_k^2 - a_{k-1}a_{k+1}                     [refuted last round]
  L2  Laguerre         (n-k)^2 a_k^2 - (n-k+1)(n-k-1) a_{k-1}a_{k+1}   (normalised Turan)
  L3  Newton           a_k^2 - a_{k-1}a_{k+1} * (k+1)(n-k+1)/(k(n-k))  (Newton's inequalities)
  L4  Hankel-3         the 3x3 Hankel minor of the coefficient sequence

CONTROL SET: configurations with a genuine complex pair at several imaginary parts.
PASS = the criterion goes NEGATIVE on the control. Anything that stays positive is useless.
"""
from mpmath import mp, mpf, mpc, matrix, det, nstr
import random
mp.dps=30
def coeffs_from(rts):
    c=[mpf(1)]
    for r in rts:
        c=[c[i]-(r*c[i-1] if i>=1 else 0) for i in range(len(c))]+[-r*c[-1]]
    return [mp.re(x) for x in c[::-1]]
def L1(a):
    return [a[k]**2-a[k-1]*a[k+1] for k in range(1,len(a)-1)]
def L3(a):
    n=len(a)-1; out=[]
    for k in range(1,n):
        f=mpf((k+1)*(n-k+1))/mpf(k*(n-k))
        out.append(a[k]**2-f*a[k-1]*a[k+1])
    return out
def L4(a):
    out=[]
    for s in range(len(a)-4):
        M=matrix(3,3)
        for i in range(3):
            for j in range(3):
                M[i,j]=a[s+i+j]
        out.append(det(M))
    return out
random.seed(11); n=6
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
print("   CONTROL FIRST: do these go negative when a complex pair is present?")
print("      imag   min L1           min L3 (Newton)   min L4 (Hankel-3)   which detect?")
for d in ('0.2','0.5','1.0','2.0','4.0'):
    c=mpc(5,mpf(d)); rts=list(base)+[c,mp.conj(c)]
    a=coeffs_from(rts)
    x1=min(L1(a)); x3=min(L3(a)); x4=min(L4(a))
    det_=[nm for nm,v in (("L1",x1),("L3",x3),("L4",x4)) if v<0]
    print("      %-6s %-16s %-17s %-19s %s"%(d,nstr(x1,8),nstr(x3,8),nstr(x4,8),",".join(det_) if det_ else "NONE"),flush=True)
print()
print("   AND the all-real arm: anything that goes negative THERE is a false alarm, not a test")
for seed in range(4):
    random.seed(seed)
    z=sorted(mpf(random.uniform(0,10)) for _ in range(n))
    a=coeffs_from(z)
    x1=min(L1(a)); x3=min(L3(a)); x4=min(L4(a))
    fa=[nm for nm,v in (("L1",x1),("L3",x3),("L4",x4)) if v<0]
    print("      all-real cfg %d   L1 %-14s L3 %-14s L4 %-14s false alarms: %s"%(seed,nstr(x1,6),nstr(x3,6),nstr(x4,6),",".join(fa) if fa else "none"),flush=True)
print()
print("DONE",flush=True)
