"""K699: a cheaper instrument -- one whose cost per certified width is lower.

The invariant d*NP = 4T comes from the spacing rule NP = 4T/d, which comes from the sealed
under-sampling theorem: the phase can swing by a full turn over a scale of d near a zero.

BUT the swing is rapid ONLY near a zero. Between zeros the phase is slow. So an ADAPTIVE
spacing -- fine near the zeros, coarse between -- breaks the invariant, because the fine
region occupies only a fraction of the height.

The zeros' ordinates are not known in advance, but their DENSITY is, and a first coarse pass
LOCATES the rapid regions. Two-pass: coarse scan to find where |zeta| is small, then refine
only there.

MEASURE: what fraction of the height needs fine sampling?
"""
from mpmath import mp, mpf, mpc, zeta, nstr
import time
mp.dps=15
T0=mpf(1); T=mpf(30)
sg=mpf('0.5001')
NC=3000
t0=time.time()
vals=[abs(zeta(mpc(sg,T0+(T-T0)*i/NC))) for i in range(NC+1)]
tc=time.time()-t0
mn=min(vals); mx=max(vals)
print("   coarse pass: %d samples in %.1fs ; |zeta| ranges %s to %s"%(NC,tc,nstr(mn,6),nstr(mx,6)),flush=True)
for thr in (0.1,0.05,0.02,0.01):
    frac=sum(1 for v in vals if v<thr*mx)/float(len(vals))
    print("      fraction of the height with |zeta| < %.2f of max : %.4f"%(thr,frac),flush=True)
print()
print("   READING: if only a small fraction needs fine sampling, the two-pass cost is")
print("   NC + frac * 4T/d instead of 4T/d, breaking the invariant by the factor frac.")
print()
print("DONE",flush=True)
