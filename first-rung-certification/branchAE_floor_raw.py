"""BN111: is the all-real FLOOR really the separation bound, or is that an assumption?

Claim under test: min |D| over all-real configurations is controlled by the closest pair.
If TRUE, the floor is the separation bound and the route closes.
If the floor is controlled by something else -- e.g. it is attained at a KNOWN extremal
configuration whose discriminant is computable -- the route stays open.

The classical fact worth testing: among all-real configurations with FIXED roots except one,
|D| is maximised at the Chebyshev/Fekete points and the MINIMUM over all configurations with a
fixed range is ZERO (two roots can coincide). So the floor over ALL all-real sets is 0.

But the campaign does not need a floor over all sets -- only over sets with a KNOWN minimum
separation. So the real question: is |D| bounded below by a function of the minimum separation
ALONE, or does it also need the configuration?
TEST: fix the minimum separation, vary everything else, and see how far |D| ranges.
"""
from mpmath import mp, mpf, nstr
import random
mp.dps=50
def disc(r):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            p*=(r[i]-r[j])**2
    return p
n=8
print("   FIXED: minimum separation s and the range [0,10]   VARIED: the other roots (K811)")
print("      s        min |D| over 200 draws   max |D|              ratio max/min")
for se in (1,2,3):
    s=mpf(10)**(-se)
    lo=None; hi=None
    random.seed(1)
    for t in range(200):
        # two roots s apart, six others random but at least s from everything
        r=[mpf(5),mpf(5)+s]
        tries=0
        while len(r)<n and tries<500:
            x=mpf(random.uniform(0,10))
            if all(abs(x-y)>=s for y in r): r.append(x)
            tries+=1
        if len(r)<n: continue
        d=disc(sorted(r))
        if lo is None or d<lo: lo=d
        if hi is None or d>hi: hi=d
    print("      1e-%-6d %-24s %-20s %s"%(se,nstr(lo,8),nstr(hi,8),nstr(hi/lo,8)),flush=True)
print()
print("   READING: a small ratio means |D| is essentially a function of s -- the floor IS the")
print("   separation bound. A huge ratio means the floor needs more than s, and the route is")
print("   blocked by something the campaign has not yet named.")
print()
print("DONE",flush=True)
