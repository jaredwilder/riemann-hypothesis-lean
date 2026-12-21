"""BN136: the SIZE dependence in exact arithmetic, pushed past failure (boundedness law).
K811: size the only variable, margin fixed at 1e-8, true counts printed.
PRICED (SC30): exact rational Sturm is superlinear in n; n=32 may be the ceiling in 100s.
"""
from fractions import Fraction as F
import random, time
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
def bits(ch):
    m=0
    for P in ch:
        for c in P: m=max(m,c.numerator.bit_length()+c.denominator.bit_length())
    return m
s=F(1,10**8)
print("   EXACT arithmetic; margin 1e-8 FIXED; size the only variable  (K811)")
print("      n      got r/c    true r/c   correct?   max bits    time")
for n in (8,12,16,20,24):
    random.seed(3)
    base=sorted(F(random.randint(1,9000),1000) for _ in range(n-2))
    a=F(5); nb=sum(1 for x in base if F(4)<x<F(6))
    t0=time.time()
    rr=pfr(list(base)+[a-s,a+s]); rc=pm(pfr(list(base)),[a*a+s*s,-2*a,F(1)])
    cr=sturm(rr); cc=sturm(rc)
    gr=sc(cr,F(4))-sc(cr,F(6)); gc=sc(cc,F(4))-sc(cc,F(6))
    ok=(gr==nb+2 and gc==nb)
    print("      %-6d %-10s %-10s %-10s %-11d %.1fs"%(n,"%d/%d"%(gr,gc),"%d/%d"%(nb+2,nb),"YES" if ok else "no",max(bits(cr),bits(cc)),time.time()-t0),flush=True)
print()
print("   READING: correctness at every n with bits growing is the honest cost; a FAILURE row")
print("   is the boundedness law's demanded finding.")
print()
print("DONE",flush=True)
