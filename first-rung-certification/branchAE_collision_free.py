"""BN120: the paired test with a COLLISION-FREE normalizer.
The old normalizer put roots at c +- sp/2, which lands on a base root when the pair sits half a
spacing away. Fix: place the two real roots at c +- eps where eps is a FIXED SMALL fraction of the
distance to the NEAREST base root, so they can never collide by construction.
The probe PROVES on its own output that no collision occurs (min gap printed).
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
print("   collision-free normalizer: real pair at c +- d0/4 where d0 = dist to nearest base root")
print("      im         #draws   complex<real   min normalizer gap   worst ratio")
for ims in ('0.3','0.1','0.03','0.01','0.003'):
    im=mpf(ims); good=0; tot=0; worst=None; mingap=None
    random.seed(2)
    for t in range(200):
        base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
        c=mpf(random.uniform(2,8))
        d0=min(abs(c-x) for x in base)
        e=d0/4
        rc=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        rr=[mpc(x,0) for x in base]+[mpc(c-e,0),mpc(c+e,0)]
        gaps=[abs(rr[i]-rr[j]) for i in range(len(rr)) for j in range(i+1,len(rr))]
        g=min(gaps)
        if mingap is None or g<mingap: mingap=g
        b=abs(disc(rr))
        if b==0: continue
        a=abs(disc(rc)); tot+=1
        if a<b: good+=1
        v=a/b
        if worst is None or v>worst: worst=v
    print("      %-10s %-8d %-14s %-20s %s"%(ims,tot,"%d/%d"%(good,tot),nstr(mingap,6),nstr(worst,8)),flush=True)
print()
print("   READING: min normalizer gap > 0 proves no collision. good==tot would REOPEN the route.")
print()
print("DONE",flush=True)
