"""BN137: run the campaign's first RELIABLE instrument on the OBJECT's own data.

The estate's law (epoch 27, W397): every cost law measured on artificial families was optimistic
until the object's own distribution was used. Test that here BEFORE any further cost work.

Use exact rationals derived from the real zeta ordinates (truncated to a fixed denominator, which
makes them exactly representable), planting a violation as a conjugate pair, and ask whether the
instrument returns the correct counts.
K811: distribution is the ONLY change from round 17; size and margin held and printed.
"""
from fractions import Fraction as F
from mpmath import mp, zetazero
import time
mp.dps=30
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
D=10**6
G=[F(int(mp.im(zetazero(j))*D),D) for j in range(1,13)]
print("   OBJECT distribution: the first 12 zeta ordinates as exact rationals (denom 1e6)")
print("   size 12 FIXED, margin the only variable  (K811)")
lo=F(30); hi=F(45)
nb=sum(1 for x in G[:10] if lo<x<hi)
print("      true counts in (%s,%s): real %d / complex %d"%(lo,hi,nb+2,nb),flush=True)
print("      s            got r/c    correct?   max bits    time")
a=G[5]
for e in (4,8,12,16):
    s=F(1,10**e); t0=time.time()
    base=G[:10]
    rr=pfr(list(base)+[a-s,a+s]); rc=pm(pfr(list(base)),[a*a+s*s,-2*a,F(1)])
    cr=sturm(rr); cc=sturm(rc)
    gr=sc(cr,lo)-sc(cr,hi); gc=sc(cc,lo)-sc(cc,hi)
    ok=(gr==nb+2 and gc==nb)
    print("      1e-%-10d %-10s %-10s %-11d %.1fs"%(e,"%d/%d"%(gr,gc),"YES" if ok else "no",max(bits(cr),bits(cc)),time.time()-t0),flush=True)
print()
print("DONE",flush=True)
