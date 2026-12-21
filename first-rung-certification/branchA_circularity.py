"""BN73: is the squared drift norm BOUNDED over a backward interval?

|drift|^2 = sum_k (sum_{j!=k} 2/(z_k-z_j))^2.  If a pair approaches separation d, each of the two
has a term ~2/d, so |drift|^2 ~ 8/d^2 -> infinity.  So the bound CANNOT be uniform - it is
exactly as unbounded as the thing it is meant to exclude.

TEST IT RATHER THAN ASSUME IT: drive a configuration backward and read |drift|^2 against the
minimum gap. If |drift|^2 * d^2 tends to a constant, the divergences are the SAME order and the
argument is exactly circular - the bound needed to forbid collision is available only if there
is no collision.

That circularity, if measured, is a real finding: it is the precise reason this route closes.
"""
from mpmath import mp, mpf, nstr
mp.dps=25
def drift(z):
    n=len(z)
    return [sum(2/(z[k]-z[j]) for j in range(n) if j!=k) for k in range(n)]
def nrm2(z): return sum(d**2 for d in drift(z))
n=8
print("   a pair driven together by hand; |drift|^2 against the gap d")
print("      d            |drift|^2        |drift|^2 * d^2    ratio to 8")
for e in (1,2,3,4,5,6):
    d=mpf(10)**(-e)
    z=[mpf(i) for i in range(n)]
    z[4]=z[3]+d
    z=sorted(z)
    q=nrm2(z)
    print("      %-12s %-16s %-18s %s"%(nstr(d,4),nstr(q,10),nstr(q*d*d,12),nstr(q*d*d/8,8)),flush=True)
print()
print("   and the log-gas fall rate over the same approach: dF1/dt = |drift|^2/2")
print("      d            dF1/dt          time to fall by 1 unit")
for e in (1,3,5):
    d=mpf(10)**(-e)
    z=[mpf(i) for i in range(n)]; z[4]=z[3]+d; z=sorted(z)
    r=nrm2(z)/2
    print("      %-12s %-15s %s"%(nstr(d,4),nstr(r,10),nstr(1/r,10)),flush=True)
print()
print("   READING: |drift|^2 * d^2 -> 8 means the bound needed to forbid the collision")
print("   diverges at exactly the rate of the collision itself.")
print()
print("DONE",flush=True)
