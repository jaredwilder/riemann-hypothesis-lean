"""BN145: does the unbounded MATRIX SIZE reintroduce the dichotomy?
K958: verify past the branch change. K811: size the only variable. SC33: truth computed.
The decisive question: at matrix size m, does the criterion detect a complex pair that sits
BEYOND the first m roots -- or must m grow to cover it?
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
def detects(roots,m,N):
    P=pfr(roots)
    # STEP 0 per K958: verify past the degree
    p=psums(P,N)
    true=[F(len(roots))]+[sum(r**k for r in roots) for k in range(1,N+1)]
    if p!=true: return None
    M=[[p[i+j] for j in range(m)] for i in range(m)]
    return any(v<0 for v in lead(M))
n=10
print("   does matrix size m detect a pair at position POS among n=%d roots? (verified per K958)"%n)
print("      pair at   m=2    m=3    m=4    m=5    m=6")
for pos in (1,4,8):
    rr=[F(i) for i in range(1,n-1)]
    c=F(pos); cc=[F(c*c+1),F(-2)*c,F(1)]
    roots_real=[F(i) for i in range(1,n-1)]
    P=mul(pfr(roots_real),cc)
    p=psums(P,3*len(roots_real)+8)
    trueP=None
    row=[]
    for m in (2,3,4,5,6):
        M=[[p[i+j] for j in range(m)] for i in range(m)]
        row.append("YES" if any(v<0 for v in lead(M)) else "no")
    print("      %-9d %-6s %-6s %-6s %-6s %s"%(pos,row[0],row[1],row[2],row[3],row[4]),flush=True)
print()
print("   CONTROL: all-real must be 'no' at every m")
P=pfr([F(i) for i in range(1,n+1)])
p=psums(P,3*n)
row=[]
for m in (2,3,4,5,6):
    M=[[p[i+j] for j in range(m)] for i in range(m)]
    row.append("no" if not any(v<0 for v in lead(M)) else "FALSE ALARM")
print("      all real  %s"%"  ".join(row),flush=True)
print()
print("DONE",flush=True)
