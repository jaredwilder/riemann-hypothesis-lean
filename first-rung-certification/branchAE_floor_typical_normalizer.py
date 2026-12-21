"""BN114, with SA14's law applied: the normalizer must be a TYPICAL member of the class.
Compare against the same roots with the pair PROJECTED ONTO the axis at the same point
(a double real root's neighbourhood is degenerate, so instead place the two at the pair's
real part +- the SAME distance the other roots typically sit, i.e. keep the configuration's
own spacing). Then hunt the MINIMUM ratio, which is the floor the decision needs.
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
print("   normalizer = same roots, pair replaced by TWO REAL roots at the local spacing (SA14)")
print("   the quantity: ratio = |D(pair at im)| / |D(real neighbour)|   -- floor is the minimum")
print("      im         min ratio            max ratio            #draws")
for ims in ('0.3','0.1','0.03','0.01','0.003'):
    im=mpf(ims); lo=hi=None; cnt=0
    random.seed(2)
    for t in range(150):
        base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
        c=mpf(random.uniform(2,8))
        sp=(base[-1]-base[0])/(n-3)          # the configuration's own typical spacing
        rp=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        rr=[mpc(x,0) for x in base]+[mpc(c-sp/2,0),mpc(c+sp/2,0)]
        dr=abs(disc(rr))
        if dr==0: continue
        v=abs(disc(rp))/dr; cnt+=1
        if lo is None or v<lo: lo=v
        if hi is None or v>hi: hi=v
    print("      %-10s %-20s %-20s %d"%(ims,nstr(lo,8),nstr(hi,8),cnt),flush=True)
print()
print("   READING: a min ratio that stays BELOW 1 and falls with im is a usable floor; the")
print("   decision fires when the observed ratio drops under the all-real minimum.")
print()
print("DONE",flush=True)
