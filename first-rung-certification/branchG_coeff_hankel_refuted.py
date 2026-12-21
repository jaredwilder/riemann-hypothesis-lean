"""BN143: is there an equivalence infinite in only ONE direction?

The double infinity came from summing over ALL zeros for EACH index. A criterion whose inner
object is a FINITE computation would be singly infinite.

Candidate the campaign can actually test: the positivity of the Hankel/Hermite form of the
TAYLOR COEFFICIENTS of the completed function (not of the zeros). Each entry is a finite
computation from finitely many coefficients; only the MATRIX SIZE is unbounded.

COMPUTED TRUTH (SC33): use a model function whose zeros are all real and known -- sinc, whose
Hankel form of Taylor coefficients should then be positive semidefinite -- and a model with a
complex pair, where it should fail. Verify BOTH before claiming anything.
"""
from fractions import Fraction as F
def hank(c,m):
    return [[c[i+j] for j in range(m)] for i in range(m)]
def leading_minors(M):
    n=len(M); out=[]
    for k in range(1,n+1):
        A=[row[:k] for row in M[:k]]
        # exact fraction-free determinant by Gaussian elimination
        A=[r[:] for r in A]; det=F(1); sgn=1
        for i in range(k):
            p=None
            for r in range(i,k):
                if A[r][i]!=0: p=r; break
            if p is None: det=F(0); break
            if p!=i: A[i],A[p]=A[p],A[i]; sgn=-sgn
            det*=A[i][i]
            inv=A[i][i]
            for r in range(i+1,k):
                f=A[r][i]/inv
                for cc in range(i,k): A[r][cc]-=f*A[i][cc]
        out.append(sgn*det if det!=0 else F(0))
    return out
PI2=F(986960440108936,100000000000000)
def sinc_coeffs(N):
    c=[F(0)]*(2*N+2); t=F(1)
    for k in range(N+1):
        c[2*k]=t; t=-t*PI2/F((2*k+2)*(2*k+3))
    return c
def poly_coeffs_from_roots(rs,N):
    P=[F(1)]
    for r in rs:
        Q=[F(0)]*(len(P)+1)
        for i,cc in enumerate(P):
            Q[i]-=r*cc; Q[i+1]+=cc
        P=Q
    P=P+[F(0)]*(2*N+2)
    return P[:2*N+2]
print("   CONTROL FIRST: all-real-root model vs complex-pair model, Hankel leading minors")
real_roots=[F(1),F(2),F(3),F(4)]
cplx=poly_coeffs_from_roots([F(1),F(2)],6)
# genuine complex pair: (x-1)(x-2)((x-5)^2+1)
import itertools
def mul(A,B):
    C=[F(0)]*(len(A)+len(B)-1)
    for i,x in enumerate(A):
        for j,y in enumerate(B): C[i+j]+=x*y
    return C
Preal=[F(1)]
for r in real_roots:
    Preal=mul(Preal,[-r,F(1)])
Pc=mul(mul([F(-1),F(1)],[F(-2),F(1)]),[F(26),F(-10),F(1)])
for tag,P in (("ALL REAL roots 1,2,3,4",Preal),("TWO real + conj pair",Pc)):
    c=P+[F(0)]*10
    M=hank(c,4)
    lm=leading_minors(M)
    neg=[i+1 for i,v in enumerate(lm) if v<0]
    print("      %-24s leading minors %s   negative at %s"%(tag,[str(v) for v in lm],neg if neg else "none"),flush=True)
print()
print("   READING: if the all-real model has no negative minor and the complex one does, the")
print("   criterion is SINGLY infinite -- only the matrix size is unbounded.")
print()
print("DONE",flush=True)
