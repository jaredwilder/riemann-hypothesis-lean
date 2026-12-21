"""K712's missed-pair gap: can a fixed-step sign scan MISS a pair of zeros?

Test it directly rather than assuming. Take the KNOWN close pair -- the Lehmer pair near
t = 7005.06 -- where two zeros sit about 0.0004 apart, and scan across it at the step used
at the low heights (0.02) and at refinements. A step coarser than the gap must MISS both.

PRICED FIRST (SC30): ~0.14 ms/eval, a few thousand evals per step setting. Under 60s.

This settles whether the low-height agreement was luck or structure, and whether the gap is
a real defect of the instrument or a hypothetical one.
"""
from mpmath import mp, mpf, siegelz, nstr
import time
mp.dps=20
A=mpf('7005.0'); B=mpf('7005.2')
print("   scanning the Lehmer pair region [%s, %s] at several steps"%(nstr(A,8),nstr(B,8)))
print("      step        evals    sign changes found")
for st in ('0.02','0.005','0.001','0.0002','0.00005'):
    h=mpf(st); n=int((B-A)/h); prev=None; c=0
    t0=time.time()
    for i in range(n+1):
        v=siegelz(A+h*i)
        if prev is not None and v*prev<0: c+=1
        prev=v
    print("      %-11s %-8d %d   (%.1fs)"%(st,n+1,c,time.time()-t0),flush=True)
print()
print("   READING: if the coarse step reports 0 and a fine step reports 2, a fixed-step scan")
print("   DEMONSTRABLY misses pairs, and the instrument's agreement at low heights is a")
print("   property of the step being finer than the local gap THERE, not a guarantee.")
print()
print("DONE",flush=True)
