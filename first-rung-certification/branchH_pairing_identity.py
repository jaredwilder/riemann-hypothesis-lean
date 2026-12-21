"""BN163: is there a route outside BOTH seals?
The two seals bound (i) instruments whose cost grows and (ii) verification over a region.
A route outside both must (a) have bounded cost AND (b) not be a verification over a region.

Epoch 28 named exactly that shape: a quotient by a finite invariant -- bounded cost (class count)
and not a verification (an implication). It was blocked because every invariant either reads Re(z)
or is blind.

The one thing never tried: an invariant that reads Re(z) only THROUGH A RELATION the functional
equation supplies -- i.e. the pairing z <-> 1-conj(z), which is defined WITHOUT knowing Re(z) and
whose FIXED POINTS are exactly the critical line. Test whether "is z a fixed point of the pairing"
is computable without evaluating Re(z), by exhibiting it as a function of the FUNCTION rather than
the point.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=25
half=mpf(1)/2
def pair(z): return 1-mp.conj(z)
print("   the pairing z -> 1-conj(z): fixed points are exactly the critical line")
print("      z                     pair(z)               z==pair(z)?   Re(z)")
for z in (mpc(half,mpf(14)), mpc(half+mpf('0.01'),mpf(14)), mpc(half-mpf('0.01'),mpf(14)), mpc(half,mpf(21))):
    p=pair(z)
    print("      %-21s %-21s %-13s %s"%(nstr(z,8),nstr(p,8),"YES" if abs(z-p)<mpf('1e-20') else "no",nstr(mp.re(z),6)),flush=True)
print()
print("   THE QUESTION: can 'z is a fixed point' be decided WITHOUT computing Re(z)?")
print("      z == 1-conj(z)  <=>  z + conj(z) == 1  <=>  2*Re(z) == 1")
print("      so the test IS a reading of Re(z), algebraically identical.")
print()
print("   verify that identity numerically (computed truth):")
for z in (mpc(half,mpf(14)), mpc(half+mpf('0.01'),mpf(14))):
    lhs=abs(z-pair(z)); rhs=abs(2*mp.re(z)-1)
    print("      z=%-20s |z-pair(z)|=%-14s |2Re(z)-1|=%-14s equal? %s"%(nstr(z,8),nstr(lhs,6),nstr(rhs,6),abs(lhs-rhs)<mpf('1e-20')),flush=True)
print()
print("DONE",flush=True)
