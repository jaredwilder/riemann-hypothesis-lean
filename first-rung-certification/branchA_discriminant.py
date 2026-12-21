"""BN82: a detector that DEGRADES TOWARD ZERO as a pair approaches the axis.

Every detector so far was built to be LARGE when the property fails. That is backwards: at the
margin the failure is INFINITESIMAL, so the right detector must be a quantity that VANISHES
exactly at the boundary and is signed on either side.

The canonical such object: the DISCRIMINANT, prod_{i<j} (z_i - z_j)^2. It is
  - exactly ZERO iff two roots coincide (the boundary case),
  - POSITIVE for all-real distinct roots,
  - and for a single complex pair its sign is NEGATIVE.

So sign(discriminant) is a detector that vanishes AT the margin and flips across it -- the exact
shape BN82 asks for. And it is computable from COEFFICIENTS alone (the resultant), so it is
non-configurational too.

CONTROL FIRST (the law): does it separate on the constructed family, and at SMALL imaginary part?
"""
from mpmath import mp, mpf, mpc, matrix, det, nstr
import random
mp.dps=40
def coeffs_from(rts):
    c=[mpc(1)]
    for r in rts:
        c=[c[i]-(r*c[i-1] if i>=1 else 0) for i in range(len(c))]+[-r*c[-1]]
    return [mp.re(x) for x in c[::-1]]
def disc_from_roots(r):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            p*= (r[i]-r[j])**2
    return mp.re(p)
random.seed(11); n=6
base=[mpc(mpf(random.uniform(0,10)),0) for _ in range(n-2)]
print("   CONTROL FIRST: sign of the discriminant, one complex pair, imaginary part -> 0")
print("      imag        discriminant             sign     detects?")
for d in ('2.0','1.0','0.5','0.1','0.01','0.001','1e-5'):
    c=mpc(5,mpf(d)); rts=list(base)+[c,mp.conj(c)]
    D=disc_from_roots(rts)
    print("      %-11s %-24s %-8s %s"%(d,nstr(D,10),"neg" if D<0 else "pos","YES" if D<0 else "no"),flush=True)
print()
print("   ALL-REAL arm: any negative here is a false alarm")
for seed in range(5):
    random.seed(seed)
    z=[mpc(mpf(random.uniform(0,10)),0) for _ in range(n)]
    D=disc_from_roots(z)
    print("      cfg %d   discriminant %-24s %s"%(seed,nstr(D,10),"FALSE ALARM" if D<0 else "ok"),flush=True)
print()
print("   and the MARGIN behaviour: does it go to 0 as the pair reaches the axis?")
for d in ('0.1','0.01','0.001','0.0001'):
    c=mpc(5,mpf(d)); rts=list(base)+[c,mp.conj(c)]
    D=disc_from_roots(rts)
    print("      imag %-9s |D| = %-22s  |D|/imag^2 = %s"%(d,nstr(abs(D),8),nstr(abs(D)/mpf(d)**2,10)),flush=True)
print()
print("DONE",flush=True)
