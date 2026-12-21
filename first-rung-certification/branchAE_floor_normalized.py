"""BN112: the floor spans 30 orders because |D| carries the configuration's SCALE.
The witness was already used NORMALISED against the all-real value of the SAME configuration --
that normalisation is what the round-24 table used, and this round's probe dropped it.

So the honest question: does the NORMALISED witness have a floor that depends only on s?
Normalise |D| by the value the SAME roots would give if the pair were real (im=0).
K811: the separation held fixed; the configuration varied; the normalisation restored.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=50
def disc(r):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            p*=(r[i]-r[j])**2
    return mp.re(p)
n=8
print("   NORMALISED witness: |D(pair at im)| / |D(same roots, pair real)|")
print("   FIXED: min separation s, pair imag = 0.01*range   VARIED: the other roots (K811)")
print("      s        min ratio            max ratio            spread")
for se in (1,2,3):
    s=mpf(10)**(-se)
    lo=hi=None
    random.seed(1)
    for t in range(120):
        base=[mpf(5),mpf(5)+s]
        tries=0
        while len(base)<n-2 and tries<500:
            x=mpf(random.uniform(0,10))
            if all(abs(x-y)>=s for y in base): base.append(x)
            tries+=1
        if len(base)<n-2: continue
        base=sorted(base)
        c=mpf(2); im=mpf('0.1')
        rp=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        rr=[mpc(x,0) for x in base]+[mpc(c,0),mpc(c+im,0)]
        dp=abs(disc(rp)); dr=abs(disc(rr))
        if dr==0: continue
        v=dp/dr
        if lo is None or v<lo: lo=v
        if hi is None or v>hi: hi=v
    print("      1e-%-6d %-20s %-20s %s"%(se,nstr(lo,8),nstr(hi,8),nstr(hi/lo,8)),flush=True)
print()
print("   READING: a SMALL spread means the normalised witness has a floor set by the margin")
print("   alone -- which is exactly the decision rule the route needs.")
print()
print("DONE",flush=True)
