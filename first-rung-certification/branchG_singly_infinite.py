"""K958 applied: verification runs PAST the degree where the branches change, to 3n.
Newton, k>n branch: p_k = sum_{i=1..n} (-1)^{i-1} e_i p_{k-i}   (FULL sum, all n terms)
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
            s=sum(((-1)**(i-1))*e[i]*p[k-i] for i in range(1,k))
            s+=((-1)**(k-1))*F(k)*e[k]
        else:
            s=sum(((-1)**(i-1))*e[i]*p[k-i] for i in range(1,n+1))
        p.append(s)
    return p
def hank(p,m): return [[p[i+j] for j in range(m)] for i in range(m)]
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
rs=[F(1),F(2),F(3),F(4)]
P=pfr(rs); N=12
p=psums(P,N)
true=[F(4)]+[sum(r**k for r in rs) for k in range(1,N+1)]
ok = p==true
print("   STEP 0 (K958): verification to index %d, PAST the degree 4"%N)
print("      recursion: %s"%[str(x) for x in p[:9]],flush=True)
print("      true     : %s"%[str(x) for x in true[:9]],flush=True)
print("      MATCH to index %d: %s"%(N,ok),flush=True)
if not ok:
    print("   ABORT."); print(); print("DONE"); raise SystemExit
print()
print("   CONTROL: all-real vs complex-pair, POWER SUM Hankel leading minors")
Pc=mul(mul([F(-1),F(1)],[F(-2),F(1)]),[F(26),F(-10),F(1)])
for tag,Q in (("ALL REAL 1,2,3,4",P),("TWO real + conj pair",Pc)):
    pp=psums(Q,12); lm=lead(hank(pp,4))
    neg=[i+1 for i,v in enumerate(lm) if v<0]
    print("      %-22s minors %s  negative at %s"%(tag,[str(v) for v in lm],neg if neg else "NONE"),flush=True)
print()
print("DONE",flush=True)
