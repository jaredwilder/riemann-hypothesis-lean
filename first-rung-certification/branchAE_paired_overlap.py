"""BN118 / K872's boundary: is the overlap REAL or an artifact of comparing configurations
with DIFFERENT root sets?

The overlap was measured by comparing a complex-pair configuration against a DIFFERENT random
all-real configuration. That is the campaign's own proxy error one more time: the classes differ
in TWO ways (pair reality AND root positions), so an overlap proves nothing about pair reality.

THE PAIRED TEST (K811): for the SAME base roots, compare the configuration with the pair complex
against the configuration with the pair real. If the complex one is ALWAYS smaller, the witness
separates PER CONFIGURATION even though the classes overlap globally -- and a per-configuration
comparison is exactly what the object supplies, since its base roots are fixed.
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
print("   PAIRED: same base roots, pair complex vs pair real. Does complex < real ALWAYS?")
print("      im         #draws   complex<real   worst ratio (complex/real)")
for ims in ('0.3','0.1','0.03','0.01','0.003'):
    im=mpf(ims); good=0; tot=0; worst=None
    random.seed(2)
    for t in range(200):
        base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
        c=mpf(random.uniform(2,8))
        sp=(base[-1]-base[0])/(n-3)
        rc=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        rr=[mpc(x,0) for x in base]+[mpc(c-sp/2,0),mpc(c+sp/2,0)]
        a=abs(disc(rc)); b=abs(disc(rr))
        if b==0: continue
        tot+=1
        if a<b: good+=1
        v=a/b
        if worst is None or v>worst: worst=v
    print("      %-10s %-8d %-14s %s"%(ims,tot,"%d/%d"%(good,tot),nstr(worst,8)),flush=True)
print()
print("   READING: good == tot at every row means the witness separates PER CONFIGURATION, and")
print("   K872's global overlap says nothing about the object, whose base roots are fixed.")
print()
print("DONE",flush=True)
