"""SA16 applied: print the RATIO of scan step to feature size beside every reading,
and show WHERE each sign change occurs so the count can be audited rather than trusted.
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=40
def H(x,roots):
    p=mpc(1)
    for r in roots: p*=(x-r)
    return mp.re(p)
def changes(roots,lo,hi,N):
    prev=None; locs=[]
    for i in range(N+1):
        x=lo+(hi-lo)*i/N
        v=H(x,roots)
        if prev is not None and v*prev<0: locs.append(x)
        prev=v
    return locs
n=6
random.seed(3)
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
a=mpf(5); lo=mpf(-1); hi=mpf(11); N=4000
step=(hi-lo)/N
print("   base roots: %s"%", ".join(nstr(x,6) for x in base),flush=True)
print("   scan step = %s   (SA16: ratio to feature 2s printed per row)"%nstr(step,6))
print("      s            2s            step/2s        real count   complex count")
for ss in ('0.5','0.01','0.0001','0.00001'):
    s=mpf(ss)
    rr=[mpc(x,0) for x in base]+[mpc(a-s,0),mpc(a+s,0)]
    rc=[mpc(x,0) for x in base]+[mpc(a,s),mpc(a,-s)]
    lr=changes(rr,lo,hi,N); lc=changes(rc,lo,hi,N)
    print("      %-12s %-13s %-14s %-12d %d"%(ss,nstr(2*s,6),nstr(step/(2*s),6),len(lr),len(lc)),flush=True)
    if ss=='0.00001':
        print("        real-pair change locations: %s"%", ".join(nstr(x,8) for x in lr),flush=True)
        print("        complex-pair change locations: %s"%", ".join(nstr(x,8) for x in lc),flush=True)
        print("        base roots for comparison:  %s"%", ".join(nstr(x,8) for x in base),flush=True)
print()
print("DONE",flush=True)
