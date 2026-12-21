"""SA17 applied: the predicate now checks CORRECTNESS against the known true counts.
True counts in [4,6]: real config has base roots in [4,6] plus the two planted -> known exactly.
K811: one variable per arm; both true values printed beside every reading.
"""
from mpmath import mp, mpf, nstr
import random
def pm(A,B):
    C=[mpf(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
def pfr(rs):
    P=[mpf(1)]
    for r in rs: P=pm(P,[-r,mpf(1)])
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
def run(n,dps,s):
    mp.dps=dps
    random.seed(3)
    base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
    a=mpf(5)
    nb=sum(1 for x in base if mpf(4)<x<mpf(6))      # TRUE base count in (4,6)
    tr=nb+2; tc=nb                                   # true real / true complex
    rr=pfr(list(base)+[a-s,a+s])
    rc=pm(pfr(list(base)),[a*a+s*s,-2*a,mpf(1)])
    cr=sturm(rr); cc=sturm(rc)
    gr=sc(cr,mpf(4))-sc(cr,mpf(6)); gc=sc(cc,mpf(4))-sc(cc,mpf(6))
    return gr,gc,tr,tc,(gr==tr and gc==tc)
n=12
print("   CORRECTNESS predicate (SA17): both counts must EQUAL their known true values")
print("      s          digits   got r/c     true r/c    correct?")
for e in (4,8,12,16):
    for d in (10,20,30,50):
        gr,gc,tr,tc,ok=run(n,d,mpf(10)**(-e))
        print("      1e-%-8d %-8d %-11s %-11s %s"%(e,d,"%d/%d"%(gr,gc),"%d/%d"%(tr,tc),"YES" if ok else "no"),flush=True)
    print(flush=True)
mp.dps=30
print("DONE",flush=True)
