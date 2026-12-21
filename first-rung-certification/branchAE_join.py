"""BN88: the campaign has always asked a question whose answer NEEDS resolution at the margin.

Every instrument asked: "is THIS pair off the line, and by how much?"  That question's answer is
margin-sized, so its cost is margin-sized. K791 says this is one obstruction.

The escape must change the QUESTION. A question whose answer is margin-INDEPENDENT:

    "is the number of zeros in this REGION equal to the number ON the line in it?"

Both sides are INTEGERS. The difference is 0 or >= 2. There is no small answer -- the quantity
being compared has a GAP of 2 built into it, so no resolution below that gap is ever needed.

That is exactly branch E's integer instrument. And branch E's blocker was a SEPARATION bound.
So the two lanes' blockers may cancel: branch A's Hermite signature counts real roots WITHOUT
locating them, which is precisely what branch E needed and could not get from sign changes.

TEST: does the Hermite signature of a WINDOWED moment problem count real zeros in a region
without needing their separations?
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import random
mp.dps=50
def hankel_from(rts,m):
    p=[sum(r**k for r in rts) for k in range(0,2*m)]
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
def sig(M,tol=mpf(10)**-30):
    ev=mp.eigsy(M,eigvals_only=True)
    return sum(1 for x in ev if x>tol)-sum(1 for x in ev if x<-tol)
print("   does the signature count REAL roots without knowing their separations?")
print("      config                              #real  signature   match?")
tests=[]
random.seed(5)
for k in (0,1,2):
    n=6
    r=[mpf(random.uniform(0,10)) for _ in range(n-2*k)]
    for m in range(k): r+= [mpc(mpf(3+m),mpf('0.7')),mpc(mpf(3+m),-mpf('0.7'))]
    tests.append(("%d complex pairs"%k,r,n-2*k))
# CLOSE real roots: the case a separation-based method fails on
r=[mpf(1),mpf(2),mpf(3),mpf(4),mpf(5),mpf(5)+mpf('1e-9')]
tests.append(("6 real, two 1e-9 apart",r,6))
r=[mpf(1),mpf(2),mpf(3),mpf(4),mpf(5),mpf(5)+mpf('1e-15')]
tests.append(("6 real, two 1e-15 apart",r,6))
for tag,r,nreal in tests:
    M=hankel_from(r,len(r))
    s=sig(M)
    print("      %-35s %-6d %-11d %s"%(tag,nreal,s,"YES" if s==nreal else "NO"),flush=True)
print()
print("   READING: correct signature on CLOSE real roots means the count needs no separation")
print("   bound -- which is exactly what branch E lacked.")
print()
print("DONE",flush=True)
