"""BN132: push ALL THREE untested axes past failure (the boundedness law).
K811: one variable per arm, everything else fixed and shown.
"""
from mpmath import mp, mpf, nstr
import random
def polymul(A,B):
    C=[mpf(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
def polyfromroots(rs):
    P=[mpf(1)]
    for r in rs: P=polymul(P,[-r,mpf(1)])
    return P
def deriv(P): return [P[i]*i for i in range(1,len(P))]
def polymod(A,B):
    A=A[:]
    while len(A)>=len(B) and any(x!=0 for x in A):
        if A[-1]==0: A.pop(); continue
        c=A[-1]/B[-1]; d=len(A)-len(B)
        for i in range(len(B)): A[d+i]-=c*B[i]
        A.pop()
    return A if A else [mpf(0)]
def sturm(P):
    ch=[P,deriv(P)]
    while len(ch[-1])>1:
        r=polymod(ch[-2],ch[-1])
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
def run(n,dps,s):
    mp.dps=dps
    random.seed(3)
    base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
    a=mpf(5)
    rr=polyfromroots(list(base)+[a-s,a+s])
    rc=polymul(polyfromroots(list(base)),[a*a+s*s,-2*a,mpf(1)])
    cr=sturm(rr); cc=sturm(rc)
    return sc(cr,mpf(4))-sc(cr,mpf(6)), sc(cc,mpf(4))-sc(cc,mpf(6)), len(cr)
print("   ARM 1: MARGIN pushed (n=6, 50 digits fixed)")
print("      s              real/complex   chain len   separates?")
for e in (8,12,16,24,40):
    r,c,L=run(6,50,mpf(10)**(-e))
    print("      1e-%-12d %-14s %-11d %s"%(e,"%d/%d"%(r,c),L,"yes" if r!=c else "NO"),flush=True)
print()
print("   ARM 2: SIZE pushed (s=1e-8, 50 digits fixed)")
print("      n              real/complex   chain len   separates?")
for n in (6,10,16,24,32):
    r,c,L=run(n,50,mpf(10)**-8)
    print("      %-14d %-14s %-11d %s"%(n,"%d/%d"%(r,c),L,"yes" if r!=c else "NO"),flush=True)
print()
print("   ARM 3: PRECISION pushed DOWN (n=16, s=1e-8)")
print("      digits         real/complex   chain len   separates?")
for d in (50,30,20,15,10):
    r,c,L=run(16,d,mpf(10)**-8)
    print("      %-14d %-14s %-11d %s"%(d,"%d/%d"%(r,c),L,"yes" if r!=c else "NO"),flush=True)
mp.dps=30
print()
print("DONE",flush=True)
