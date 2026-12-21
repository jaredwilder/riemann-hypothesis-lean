"""SC33 applied: truth COMPUTED from the construction, assembly VERIFIED on a known case.
Coefficient-side test: round the exact polynomial's coefficients to k digits, count exactly.
"""
from fractions import Fraction as F
import random
def pm(A,B):
    C=[F(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
def pfr(rs):
    P=[F(1)]
    for r in rs: P=pm(P,[-r,F(1)])
    return P
def dv(P): return [P[i]*i for i in range(1,len(P))]
def pmod(A,B):
    A=A[:]
    while len(A)>=len(B) and any(x!=0 for x in A):
        if A[-1]==0: A.pop(); continue
        c=A[-1]/B[-1]; d=len(A)-len(B)
        for i in range(len(B)): A[d+i]-=c*B[i]
        A.pop()
    return A if A else [F(0)]
def sturm(P):
    ch=[P,dv(P)]
    while len(ch[-1])>1:
        r=pmod(ch[-2],ch[-1])
        if all(x==0 for x in r): break
        ch.append([-x for x in r])
    return ch
def ev(P,x):
    s=F(0)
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
def cnt(P,lo,hi):
    ch=sturm(P); return sc(ch,lo)-sc(ch,hi)
# STEP 0: verify the assembly on a KNOWN case
P=pfr([F(1),F(2),F(3)])
print("   STEP 0 (SC33): assembly check. roots 1,2,3 -> count in (0,4) should be 3: got %d"%cnt(P,F(0),F(4)),flush=True)
Q=pm(pfr([F(1)]),[F(26),F(-10),F(1)])   # (x-1)((x-5)^2+1): one real root, one conj pair
print("   assembly check 2. (x-1)((x-5)^2+1) -> count in (0,7) should be 1: got %d"%cnt(Q,F(0),F(7)),flush=True)
print()
lo,hi=F(4),F(6)
base=[F(1),F(2),F(3),F(7),F(8),F(9)]
nb=sum(1 for x in base if lo<x<hi)          # COMPUTED truth
a=F(5)
print("   base roots %s ; COMPUTED base count in (4,6) = %d"%(base,nb),flush=True)
print("      s          true r/c   k=6      k=12     k=20     k=30")
for e in (2,4,6,8):
    s=F(1,10**e)
    tr,tc=nb+2,nb
    Pr=pfr(list(base)+[a-s,a+s])
    Pc=pm(pfr(list(base)),[a*a+s*s,F(-2)*a,F(1)])
    row=[]
    for k in (6,12,20,30):
        M=10**k
        Rr=[F(round(c*M),M) for c in Pr]
        Rc=[F(round(c*M),M) for c in Pc]
        gr=cnt(Rr,lo,hi); gc=cnt(Rc,lo,hi)
        row.append("%d/%d%s"%(gr,gc,"" if (gr==tr and gc==tc) else "*"))
    print("      1e-%-8d %-10s %-8s %-8s %-8s %s"%(e,"%d/%d"%(tr,tc),row[0],row[1],row[2],row[3]),flush=True)
print("      (* = wrong)")
print()
print("DONE",flush=True)
