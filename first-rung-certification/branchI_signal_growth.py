"""BN194 exit 2: read a quantity whose SIGNAL grows faster than the term that could absorb it.
The count's signal is fixed at 2 forever. The second moment's signal is not.
A violating quadruple at (d,t) against the two on-line pairs that best match it: how big is the
residual in p2, as a function of HEIGHT at fixed displacement? If it grows with t while the
count signal stays 2, then at large height the moment is the sensitive instrument and the count
is the blunt one -- the opposite of what the epoch assumed when it priced the bridge on counts.
K811: height is the swept variable, printed. Truth: direct sums.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=30
half=mpf(1)/2
def pk(S,k): return sum(w**k for w in S)
def quad(d,t):
    z=mpc(half+d,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
print("   signal size against HEIGHT, displacement fixed; count signal is 2 at every row")
print("      t          count signal   p2 signal (vs 2 pairs at t)   p4 signal")
for ts in ('10','50','200','1000','5000','20000'):
    t=mpf(ts); d=mpf('0.1')
    Q=quad(d,t)
    on=pair(t)+pair(t)       # the naive on-line comparison at the same height
    s2=abs(mp.re(pk(Q,2)-pk(on,2)))
    s4=abs(mp.re(pk(Q,4)-pk(on,4)))
    print("      %-10s %-14d %-29s %s"%(ts,2,nstr(s2,10),nstr(s4,10)),flush=True)
print()
print("   ratio of consecutive p2 signals (to expose the growth law):")
prev=None
for ts in ('10','50','200','1000','5000','20000'):
    t=mpf(ts); d=mpf('0.1')
    s2=abs(mp.re(pk(quad(d,t),2)-pk(pair(t)+pair(t),2)))
    if prev is not None:
        print("      t %-8s -> %-8s   signal ratio %s   height ratio %s"%(pt,ts,nstr(s2/prev,8),nstr(t/mpf(pt),8)),flush=True)
    prev=s2; pt=ts
print()
print("DONE",flush=True)
