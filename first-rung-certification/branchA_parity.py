"""BN84: can the EXCLUDED remainder be signed WITHOUT assuming the excluded zeros are real?

A pair (z_i, z_j) contributes (z_i - z_j)^2 to the discriminant. For a CONJUGATE PAIR of
non-real zeros a+bi, a-bi the two cross-terms with any real zero r are
    (r - a - bi)^2 (r - a + bi)^2 = |r - a - bi|^4 > 0     -- POSITIVE, automatically.
And the pair with ITSELF contributes (2bi)^2 = -4b^2 < 0.

So: EVERY pair contributes positively EXCEPT a conjugate pair with itself. The remainder is
positive unless it CONTAINS a complex pair -- and if it does, the whole discriminant is negative
anyway (that is the detection).

TEST THIS EXACTLY: build configurations with complex pairs INSIDE and OUTSIDE a window and check
whether the window sign still decides.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=40
def pairprod(rts):
    p=mpf(1)
    for i in range(len(rts)):
        for j in range(i+1,len(rts)):
            p*=(rts[i]-rts[j])**2
    return mp.re(p)
random.seed(7)
real=[mpc(mpf(random.uniform(0,10)),0) for _ in range(6)]
print("   CLAIM under test: every pair contributes POSITIVELY except a conjugate pair with itself")
print("      case                                   contribution        sign")
r=real[0]; a=mpc(5,1)
cross=mp.re((r-a)**2*(r-mp.conj(a))**2)
print("      real x complex-pair (both cross terms)  %-19s %s"%(nstr(cross,10),"POSITIVE" if cross>0 else "negative"),flush=True)
self_=mp.re((a-mp.conj(a))**2)
print("      conjugate pair with ITSELF             %-19s %s"%(nstr(self_,10),"POSITIVE" if self_>0 else "NEGATIVE"),flush=True)
b=mpc(2,mpf('0.7'))
two=mp.re((a-b)**2*(a-mp.conj(b))**2*(mp.conj(a)-b)**2*(mp.conj(a)-mp.conj(b))**2)
print("      two DISTINCT conjugate pairs (4 terms) %-19s %s"%(nstr(two,10),"POSITIVE" if two>0 else "negative"),flush=True)
print()
print("   CONSEQUENCE TEST: sign of the full discriminant vs the NUMBER of complex pairs")
print("      #complex pairs   discriminant sign     predicted (-1)^k")
for k in (0,1,2,3):
    rts=list(real[:6-2*k]) if 6-2*k>0 else []
    for m in range(k):
        rts=rts+[mpc(mpf(3+m),mpf('0.6')),mpc(mpf(3+m),-mpf('0.6'))]
    if len(rts)<2: continue
    D=pairprod(rts)
    pred="neg" if k%2==1 else "pos"
    got="neg" if D<0 else "pos"
    print("      %-16d %-21s %-16s %s"%(k,got,pred,"MATCH" if got==pred else "MISMATCH"),flush=True)
print()
print("DONE",flush=True)
