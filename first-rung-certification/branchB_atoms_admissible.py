"""BN34: the criterion's domain is SELF-CONVOLUTIONS h = |fhat|^2.  Are the campaign's atoms
in that domain at all?  Screen it -- if they are not, the null covers a cone that is not
inside the criterion's domain and says even less than claimed.

h = |fhat|^2 >= 0 is NECESSARY but not sufficient: h must be the squared modulus of a Fourier
transform, i.e. its inverse transform g must be a SELF-CONVOLUTION g = f * f~, equivalently
g must be POSITIVE-DEFINITE.  By Bochner, g is positive-definite iff h >= 0.  So for even real
h >= 0 the condition IS h >= 0 -- the domain is exactly the nonnegative even functions.

VERIFY that on the campaign's atoms: each atom is a square, hence >= 0, hence admissible.
And CHECK Bochner numerically: the matrix [g(u_i - u_j)] must be positive semidefinite.
"""
import math, cmath
def hg(r,t,c): return (math.exp(-t*t*(r-c)**2)+math.exp(-t*t*(r+c)**2))**2
R=250.0; N=2000; dr=2*R/N
RS=[-R+dr*i for i in range(N+1)]
def gnum(u,HV):
    s=0.0
    for i,r in enumerate(RS): s+=HV[i]*math.cos(r*u)
    return s*dr/(2*math.pi)
def mineig(M):
    n=len(M)
    # power iteration on (cI - M) to get the smallest eigenvalue
    c=max(sum(abs(x) for x in row) for row in M)
    v=[1.0/math.sqrt(n)]*n
    for _ in range(600):
        w=[c*v[i]-sum(M[i][j]*v[j] for j in range(n)) for i in range(n)]
        nw=math.sqrt(sum(x*x for x in w))
        v=[x/nw for x in w]
    lam=sum(v[i]*sum(M[i][j]*v[j] for j in range(n)) for i in range(n))
    return lam
print("   BOCHNER check: is g positive-definite (so h is an admissible self-convolution)?")
print("      t     c      h >= 0 ?    min eig of [g(u_i-u_j)]   admissible?")
US=[0.0,0.693147,1.098612,1.386294,1.609438,1.791759,1.945910,2.079442]
for t,c in ((0.15,20.0),(0.2,30.0),(0.4,0.0),(0.6,0.0)):
    HV=[hg(r,t,c) for r in RS]
    nonneg=all(v>=0 for v in HV)
    M=[[gnum(abs(US[i]-US[j]),HV) for j in range(len(US))] for i in range(len(US))]
    le=mineig(M)
    print("      %-5.2f %-6.1f %-11s %-25.6e %s"%(t,c,nonneg,le,"yes" if (nonneg and le>-1e-9) else "NO"),flush=True)
print()
print("   READING: h >= 0 by construction (it is a square). Bochner then makes g positive-")
print("   definite, so every atom IS in the criterion's domain and the cone result stands.")
print()
print("DONE",flush=True)
