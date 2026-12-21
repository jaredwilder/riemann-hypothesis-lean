"""BN74: a drift bound from the object's ANALYTIC structure, not its root separations.

The drift at z_k is sum_{j!=k} 2/(z_k-z_j).  For a function H with zeros {z_j}, that sum is an
ANALYTIC object: it equals  -H''(z_k)/H'(z_k)  (the standard identity for a simple zero of an
entire function of genus <= 1).

So |drift| at a zero is computable from DERIVATIVES OF H THERE, with no reference to any other
zero's position. That breaks the circularity IF the ratio H''/H' admits a bound from H's own
analytic data.

TEST THE IDENTITY FIRST (never assume it): build an exact polynomial with known roots, compute
both sides, compare. Then read what the ratio looks like on the real object.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero, diff, zeta
import random
mp.dps=30
print("   STEP 1  identity check on exact polynomials:  sum_{j!=k} 2/(z_k-z_j)  vs  -H''(z_k)/H'(z_k)")
print("      cfg  n    lhs (sum)         rhs (-H''/H')     rel diff")
worst=0
for seed in range(5):
    random.seed(seed); n=6
    r=[mpf(random.uniform(0,10)) for _ in range(n)]
    def H(x):
        p=mpf(1)
        for rr in r: p*=(x-rr)
        return p
    k=2; zk=r[k]
    lhs=sum(2/(zk-r[j]) for j in range(n) if j!=k)
    h1=diff(H,zk,1); h2=diff(H,zk,2)
    rhs=-h2/h1
    rel=abs(lhs-rhs)/abs(lhs)
    worst=max(worst,float(rel))
    print("      %-4d %-4d %-17s %-17s %s"%(seed,n,nstr(lhs,10),nstr(rhs,10),nstr(rel,4)),flush=True)
print("      worst relative difference: %.3e"%worst,flush=True)
print()
print("   STEP 2  the ratio on the OBJECT: -xi''/xi' at the first zeta zeros")
print("      j    gamma_j        |-H''/H'|        vs 2/(local gap)")
g=[mp.im(zetazero(j)) for j in range(1,9)]
def XI(s):
    return zeta(s)
for j in (1,2,3,4,5,6):
    zk=mpc(mpf(1)/2,g[j-1])
    h1=diff(zeta,zk,1); h2=diff(zeta,zk,2)
    rt=abs(h2/h1)
    gap=min(abs(g[j-1]-g[i]) for i in range(len(g)) if i!=j-1)
    print("      %-4d %-14s %-16s %s"%(j,nstr(g[j-1],8),nstr(rt,10),nstr(2/gap,10)),flush=True)
print()
print("   READING: the identity makes |drift| an ANALYTIC quantity at the zero. If it is")
print("   bounded by data of H that does not reference other zeros, the circularity breaks.")
print()
print("DONE",flush=True)
