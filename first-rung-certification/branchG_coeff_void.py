"""K931's discharge condition: an instrument exact on the COEFFICIENTS, not the roots.

The object's zeros are irrational; its COEFFICIENTS (Taylor coefficients of the completed
function) are computable to any precision and, crucially, a Sturm chain needs only the polynomial
-- never the roots. So build the polynomial from RATIONAL COEFFICIENTS directly.

The remaining question is whether a rational APPROXIMATION of the true coefficients gives the
right count. That is a perturbation question with a computable answer: the count is right iff no
root crosses the interval endpoints under the perturbation.

SYMBOLIC SCREEN FIRST (SA15): take a polynomial with known roots, round its coefficients to k
decimal places, and ask whether the exact Sturm count on the ROUNDED polynomial matches the true
count of the ORIGINAL. Measure how many coefficient digits are needed vs the margin.
"""
from fractions import Fraction as F
from mpmath import mp, mpf, nstr
import random
mp.dps=60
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
n=8
print("   COEFFICIENT-side: round the coefficients to k digits, count exactly on the rounded poly")
print("      s          true r/c   k=6      k=12     k=20     k=30")
random.seed(3)
for e in (2,4,6,8):
    s=mpf(10)**(-e)
    base=[mpf(1),mpf(2),mpf(3),mpf(6),mpf(7),mpf(8)]
    a=mpf(5)
    def build(roots):
        P=[mpf(1)]
        for r in roots:
            Q=[mpf(0)]*(len(P)+1)
            for i,c in enumerate(P):
                Q[i]-=r*c; Q[i+1]+=c
            P=Q
        return P
    Pr=build(base+[a-s,a+s])
    Pc=build(base)
    Pc=[ (Pc[i-2] if i>=2 else mpf(0)) + (-2*a*Pc[i-1] if i>=1 else mpf(0)) + (a*a+s*s)*Pc[i] if i<len(Pc) else mpf(0) for i in range(len(Pc)+2)]
    tr,tc=3,1
    row=[]
    for k in (6,12,20,30):
        Rr=[F(int(round(float(mp.nstr(c,40)) if False else 0)) ,1) for c in []]
        Rr=[F(round(c*10**k))/F(10**k) for c in Pr] if False else [F(int(mp.nint(c*mpf(10)**k)),10**k) for c in Pr]
        Rc=[F(int(mp.nint(c*mpf(10)**k)),10**k) for c in Pc]
        gr=cnt(Rr,F(4),F(6)); gc=cnt(Rc,F(4),F(6))
        row.append("%d/%d%s"%(gr,gc,"" if (gr==tr and gc==tc) else "*"))
    print("      1e-%-8d %-10s %-8s %-8s %-8s %s"%(e,"%d/%d"%(tr,tc),row[0],row[1],row[2],row[3]),flush=True)
print("      (* marks a WRONG count)")
print()
print("DONE",flush=True)
