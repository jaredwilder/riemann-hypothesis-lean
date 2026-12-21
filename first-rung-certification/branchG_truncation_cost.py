"""BN139: the entire-function truncation, attacked with the coefficient-side instrument.

Epoch 23 recorded: every truncation of an entire function with infinitely many zeros LOSES zeros.
True. But the instrument counts zeros in a BOUNDED INTERVAL, and the question is whether the
truncation's zeros in that interval match the entire function's.

SYMBOLIC SCREEN FIRST (SA15) + computed truth (SC33): take a function whose zeros are KNOWN
exactly -- sin(pi x)/(pi x), whose zeros are the nonzero integers -- truncate its Taylor series at
degree 2m, and count the truncation's real roots in a fixed interval against the KNOWN true count.
Measure how the degree must grow with the interval.
"""
from fractions import Fraction as F
def pm(A,B):
    C=[F(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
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
def sinc_taylor(m):
    # sin(pi x)/(pi x) = sum_{k>=0} (-1)^k (pi x)^{2k} / (2k+1)!  -- pi^2 as an exact rational approx
    PI2=F(986960440108936,100000000000000)   # pi^2 to 14 places, EXACT rational
    P=[F(0)]*(2*m+1)
    t=F(1)
    for k in range(m+1):
        P[2*k]=t
        t=-t*PI2/F((2*k+2)*(2*k+3))
    return P
print("   sinc truncation: TRUE zeros are the nonzero integers (computed truth, SC33)")
print("      interval    true count   m=6    m=10   m=14   m=18")
for lo,hi in ((F(-3),F(3)),(F(-5),F(5)),(F(-7),F(7))):
    true=sum(1 for k in range(int(lo),int(hi)+1) if k!=0 and lo<k<hi)
    row=[]
    for m in (6,10,14,18):
        P=sinc_taylor(m)
        g=cnt(P,lo,hi)
        row.append("%d%s"%(g,"" if g==true else "*"))
    print("      (%s,%s)%s  %-12d %-6s %-6s %-6s %s"%(lo,hi," "*(6-len(str(lo))-len(str(hi))),true,row[0],row[1],row[2],row[3]),flush=True)
print("      (* = wrong)")
print()
print("   READING: the degree needed to get the interval right is the truncation cost, and it")
print("   growing with the interval is exactly what epoch 23 recorded.")
print()
print("DONE",flush=True)
