"""K878: what distinguishes the FAILING configurations from the passing ones?
K811: at a fixed margin, record a feature of each draw and compare the two groups.
Candidate feature: the distance from the pair's real part to the NEAREST base root, in units
of the local spacing. If failures are exactly the near-collision cases, the witness fails only
where the REAL comparison configuration is itself degenerate -- which is the normalizer problem
returning, not a defect of the witness.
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
print("   at each margin: the nearest-root distance (in local spacings) of PASS vs FAIL draws")
print("      im        #fail  fail: min/median/max d     pass: min/median/max d")
for ims in ('0.3','0.1','0.03','0.003'):
    im=mpf(ims); F=[]; P=[]
    random.seed(2)
    for t in range(200):
        base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
        c=mpf(random.uniform(2,8))
        sp=(base[-1]-base[0])/(n-3)
        d=min(abs(c-x) for x in base)/sp
        rc=[mpc(x,0) for x in base]+[mpc(c,im),mpc(c,-im)]
        rr=[mpc(x,0) for x in base]+[mpc(c-sp/2,0),mpc(c+sp/2,0)]
        a=abs(disc(rc)); b=abs(disc(rr))
        if b==0: continue
        (P if a<b else F).append(d)
    def st(v):
        if not v: return "-"
        v=sorted(v); return "%s/%s/%s"%(nstr(v[0],3),nstr(v[len(v)//2],3),nstr(v[-1],3))
    print("      %-9s %-6d %-26s %s"%(ims,len(F),st(F),st(P)),flush=True)
print()
print("   READING: if FAIL draws have systematically SMALLER nearest-root distance, the failures")
print("   are near-collisions in the NORMALIZER, not defects of the witness.")
print()
print("DONE",flush=True)
