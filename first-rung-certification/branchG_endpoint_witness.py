"""K913's discharge: a discrete witness that needs NO sample inside the margin window.

The grid requirement came from SAMPLING to find sign changes. A STURM SEQUENCE counts real roots
in an interval with NO sampling at all -- it evaluates a polynomial remainder chain at the two
ENDPOINTS only. Its cost is the chain length, not the margin.

SYMBOLIC SCREEN FIRST (SA15): for H(x) = (x-a)^2 - s^2 the Sturm chain is H, H', and the constant
remainder; sign changes at the endpoints differ by 2 when both roots are inside. For (x-a)^2 + s^2
there are no real roots and the difference is 0. So it separates, using only endpoint evaluations.
VERIFY, and print the number of evaluations against the margin.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=50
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
    A=A[:]; 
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
def sgn_changes(ch,x):
    prev=None; c=0
    for P in ch:
        v=ev(P,x)
        if v==0: continue
        s=1 if v>0 else -1
        if prev is not None and s!=prev: c+=1
        prev=s
    return c
n=6
random.seed(3)
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
a=mpf(5)
print("   STURM: real-root count in [4,6] from ENDPOINT evaluations only (no grid)")
print("      s            real count   complex count   evaluations   step needed by a grid")
for ss in ('0.5','0.01','0.0001','0.000001','0.00000001'):
    s=mpf(ss)
    rr=polyfromroots(list(base)+[a-s,a+s])
    rc=polyfromroots(list(base))
    rc=polymul(rc,[a*a+s*s,-2*a,mpf(1)])
    cr=sturm(rr); cc=sturm(rc)
    nr=sgn_changes(cr,mpf(4))-sgn_changes(cr,mpf(6))
    nc=sgn_changes(cc,mpf(4))-sgn_changes(cc,mpf(6))
    print("      %-12s %-12d %-15d %-13d %s"%(ss,nr,nc,2*len(cr),nstr(2*s,6)),flush=True)
print()
print("   READING: a constant evaluation count while the grid's required step collapses is a")
print("   witness whose cost does NOT depend on the margin -- the escape K913 names.")
print()
print("DONE",flush=True)
