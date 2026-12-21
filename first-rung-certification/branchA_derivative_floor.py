"""BN76: can the first derivative at a zero be bounded BELOW by analytic data?

If |H'(z_k)| >= m > 0 for all zeros, no two zeros can merge (a merger forces H'=0 there). So a
lower bound on |H'| at zeros IS the collision exclusion, directly -- no drift, no energy.

But H' at a zero of an entire function with infinitely many zeros involves the product over all
OTHER zeros, so it may be circular in the same way. TEST the structure rather than assume:

  For H(z) = prod (1 - z/z_j),  H'(z_k) = (-1/z_k) prod_{j!=k} (1 - z_k/z_j).

Measure |H'(z_k)| on exact finite configurations as a pair closes, and see whether it vanishes
LINEARLY in the gap (circular, same order as before) or slower.
"""
from mpmath import mp, mpf, nstr
mp.dps=30
n=8
print("   |H'(z_k)| at the closing pair, as the gap d shrinks (H = prod (x - z_j))")
print("      d            |H'| at z_k       |H'| / d         ratio stable?")
prev=None
for e in (1,2,3,4,5,6):
    d=mpf(10)**(-e)
    z=[mpf(i) for i in range(n)]
    z[4]=z[3]+d
    z=sorted(z)
    k=z.index(z[3])
    zk=z[3]
    hp=mpf(1)
    for j in range(n):
        if z[j]!=zk: hp*= (zk-z[j])
    r=abs(hp)/d
    st="" if prev is None else "   change %s"%nstr(abs(r-prev)/abs(prev),4)
    print("      %-12s %-17s %-16s%s"%(nstr(d,4),nstr(abs(hp),10),nstr(r,10),st),flush=True)
    prev=r
print()
print("   READING: |H'| proportional to d means the lower bound on |H'| and the lower bound on")
print("   d are the SAME statement -- the circularity survives the change of representation.")
print()
print("   and the OTHER factor: |H'|/d with the closing pair REMOVED from the product")
for e in (1,3,5):
    d=mpf(10)**(-e)
    z=[mpf(i) for i in range(n)]; z[4]=z[3]+d; z=sorted(z)
    zk=z[3]
    hp=mpf(1)
    for j in range(n):
        if z[j]!=zk and abs(z[j]-zk)>d*2: hp*=(zk-z[j])
    print("      d=%-10s  product over FAR zeros only = %s"%(nstr(d,4),nstr(abs(hp),10)),flush=True)
print()
print("DONE",flush=True)
