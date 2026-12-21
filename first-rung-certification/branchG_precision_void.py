"""BN133: the PRECISION law's exact form. Three points cannot fix it; measure many.
K811: n FIXED at 12, margin the only variable; find the MINIMUM digits that separate.
"""
from mpmath import mp, mpf, nstr
import random
def polymul(A,B):
    C=[mpf(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
def pfr(rs):
    P=[mpf(1)]
    for r in rs: P=polymul(P,[-r,mpf(1)])
    return P
def dv(P): return [P[i]*i for i in range(1,len(P))]
def pmod(A,B):
    A=A[:]
    while len(A)>=len(B) and any(x!=0 for x in A):
        if A[-1]==0: A.pop(); continue
        c=A[-1]/B[-1]; d=len(A)-len(B)
        for i in range(len(B)): A[d+i]-=c*B[i]
        A.pop()
    return A if A else [mpf(0)]
def sturm(P):
    ch=[P,dv(P)]
    while len(ch[-1])>1:
        r=pmod(ch[-2],ch[-1])
        if all(x==0 for x in r): break
        ch.append([-x for x in r])
    return ch
def ev(P,x):
    s=mpf(0)
    for c in reversed(P): s=s*x+c
    return s
def sc(ch,x):
    prev=None; c=0
    for P in ch:
        v=ev(P,x)
        if v==0: continue
        s=1 if v>0 else -1
        if prev is not None and s!=prev: c+=1
        prev=s
    return c
def sep(n,dps,s):
    mp.dps=dps
    random.seed(3)
    base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
    a=mpf(5)
    rr=pfr(list(base)+[a-s,a+s])
    rc=polymul(pfr(list(base)),[a*a+s*s,-2*a,mpf(1)])
    cr=sturm(rr); cc=sturm(rc)
    return (sc(cr,mpf(4))-sc(cr,mpf(6))) != (sc(cc,mpf(4))-sc(cc,mpf(6)))
n=12
print("   n=12 FIXED; minimum digits that separate, vs the margin  (K811)")
print("      s          log10(1/s)   min digits   digits / log10(1/s)")
for e in (4,6,8,10,12,14,16):
    s=mpf(10)**(-e); best=None
    for d in range(8,90,2):
        if sep(n,d,s): best=d; break
    print("      1e-%-8d %-12d %-12s %s"%(e,e,best,nstr(mpf(best)/e,5) if best else "-"),flush=True)
mp.dps=30
print()
print("   READING: a CONSTANT last column means digits = c * log10(1/s) -- logarithmic in the")
print("   reciprocal margin, which is the mildest possible growth short of bounded.")
print()
print("DONE",flush=True)
