"""BN121: the witness APPROACHES separation as the margin vanishes. Does it reach it in the LIMIT?

Failures 182/200 -> 3/200 and worst ratio 2.2e12 -> 19.1 across a 100x margin drop. Push the
margin three more decades. If failures reach 0 and the worst ratio drops below 1, the witness
separates in the small-margin regime -- which is EXACTLY the regime the target lives in, and the
large-margin failures would be irrelevant to RH.
K811: only the margin varies; normalizer collision-free, gap printed.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=60
def disc(r):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            p*=(r[i]-r[j])**2
    return mp.re(p)
n=8
print("   collision-free normalizer; ONLY the margin varies (K811)")
print("      im          #fail/200   worst ratio          min gap")
for ims in ('0.003','0.001','0.0003','0.0001','0.00003','0.00001'):
    im=mpf(ims); bad=0; tot=0; worst=None; mg=None
    random.seed(2)
    for t in range(200):
        base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
        c=mpf(random.uniform(2,8))
        d0=min(abs(c-x) for x in base); e=d0/4
        rc=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        rr=[mpc(x,0) for x in base]+[mpc(c-e,0),mpc(c+e,0)]
        g=min(abs(rr[i]-rr[j]) for i in range(len(rr)) for j in range(i+1,len(rr)))
        if mg is None or g<mg: mg=g
        b=abs(disc(rr))
        if b==0: continue
        a=abs(disc(rc)); tot+=1
        if a>=b: bad+=1
        v=a/b
        if worst is None or v>worst: worst=v
    print("      %-11s %-11s %-20s %s"%(ims,"%d/%d"%(bad,tot),nstr(worst,8),nstr(mg,6)),flush=True)
print()
print("   READING: #fail -> 0 AND worst ratio < 1 means separation in the small-margin regime,")
print("   which is the only regime the target inhabits.")
print()
print("DONE",flush=True)
