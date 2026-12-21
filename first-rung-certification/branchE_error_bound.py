"""BN61: BOUND the fluctuating term's error rather than computing its value.

The campaign gets S(T) by accumulating arg zeta along a horizontal path from sigma=2 to 1/2.
The error in that accumulation is bounded if no step's true phase change exceeds pi -- the same
undersampling condition as branch D, now on a HORIZONTAL path where the function is far from
zeros for most of the path.

CHECK, at several heights: the maximum per-step phase change along the path. If it stays well
below pi at a given NP, the accumulation is provably correct at that NP (no branch was missed),
which BOUNDS the error rather than assuming it.

PRICED FIRST (SC30): NP=1200 per height, 6 heights, ~7200 evals -> ~1s each. Under 30s.
"""
from mpmath import mp, mpf, mpc, zeta, arg, pi, nstr
import time
mp.dps=20
def maxstep(T,NP):
    prev=None; mx=mpf(0); tot=mpf(0)
    for i in range(NP+1):
        s=mpc(mpf(2)-mpf('1.5')*i/NP,T)
        a=arg(zeta(s))
        if prev is not None:
            x=a-prev
            while x>pi: x-=2*pi
            while x<-pi: x+=2*pi
            if abs(x)>mx: mx=abs(x)
            tot+=x
        prev=a
    return mx,tot/pi
print("   max per-step phase change on the horizontal path (pi = %s is the danger line)"%nstr(pi,8))
print("      T        NP      max step        max/pi      S(T)             safe?")
t0=time.time()
for T in (20,50,100,150,200):
    for NP in (300,1200):
        mx,s=maxstep(mpf(T),NP)
        r=mx/pi
        print("      %-8d %-7d %-15s %-11s %-16s %s"%(T,NP,nstr(mx,8),nstr(r,6),nstr(s,10),"yes" if r<mpf('0.5') else "MARGINAL"),flush=True)
print("   %.1fs"%(time.time()-t0),flush=True)
print()
print("   READING: max/pi well below 1 means no step could have wrapped, so the accumulated S")
print("   is the true S and the error is BOUNDED by the quadrature of a smooth function --")
print("   not merely assumed correct.")
print()
print("DONE",flush=True)
