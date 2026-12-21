"""BN146: the ROOT COUNT dependence -- the variable the previous round held fixed.
K811: n the only variable; pair position scaled to stay mid-configuration; m swept.
K958: recursion verified past its branch change before any reading. SC33: truth computed.
"""
from fractions import Fraction as F
def mul(A,B):
    C=[F(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
def pfr(rs):
    P=[F(1)]
    for r in rs: P=mul(P,[-r,F(1)])
    return P
def elem(P):
    n=len(P)-1
    return [F(1)]+[((-1)**k)*P[n-k]/P[n] for k in range(1,n+1)]
def psums(P,N):
    n=len(P)-1; e=elem(P); p=[F(n)]
    for k in range(1,N+1):
        if k<=n:
            s=sum(((-1)**(i-1))*e[i]*p[k-i] for i in range(1,k))+((-1)**(k-1))*F(k)*e[k]
        else:
            s=sum(((-1)**(i-1))*e[i]*p[k-i] for i in range(1,n+1))
        p.append(s)
    return p
def lead(M):
    n=len(M); out=[]
    for k in range(1,n+1):
        A=[r[:k] for r in M[:k]]; A=[r[:] for r in A]; det=F(1); sgn=1; ok=True
        for i in range(k):
            q=None
            for r in range(i,k):
                if A[r][i]!=0: q=r; break
            if q is None: ok=False; break
            if q!=i: A[i],A[q]=A[q],A[i]; sgn=-sgn
            det*=A[i][i]; inv=A[i][i]
            for r in range(i+1,k):
                f=A[r][i]/inv
                for c in range(i,k): A[r][c]-=f*A[i][c]
        out.append(sgn*det if ok else F(0))
    return out
print("   ROOT COUNT is the only variable (K811). pair at mid-configuration. m swept to find min.")
print("      n      min m detecting   control all-real clean?")
for n in (6,10,14,18,22):
    real=[F(i) for i in range(1,n-1)]
    c=F(n//2)
    P=mul(pfr(real),[c*c+1,F(-2)*c,F(1)])
    # STEP 0 (K958): verify the recursion past the degree on the ALL-REAL model of the same size
    Pr=pfr([F(i) for i in range(1,n+1)])
    N=3*n+30
    pr=psums(Pr,N)
    tr=[F(n)]+[sum(F(i)**k for i in range(1,n+1)) for k in range(1,N+1)]
    if pr!=tr:
        print("      %-6d ABORT: recursion failed verification"%n,flush=True); continue
    p=psums(P,N+30)
    best=None
    for m in range(2,13):
        M=[[p[i+j] for j in range(m)] for i in range(m)]
        if any(v<0 for v in lead(M)): best=m; break
    ctl=True
    for m in range(2,13):
        M=[[pr[i+j] for j in range(m)] for i in range(m)]
        if any(v<0 for v in lead(M)): ctl=False; break
    print("      %-6d %-17s %s"%(n,best if best else ">12","yes" if ctl else "FALSE ALARM"),flush=True)
print()
print("   READING: a CONSTANT min-m as n grows is a criterion whose cost does not grow with the")
print("   configuration -- the shape the sealed dichotomy does not touch.")
print()
print("DONE",flush=True)
