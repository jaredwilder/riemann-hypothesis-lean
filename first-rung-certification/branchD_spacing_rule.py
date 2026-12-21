"""K684: an accumulation with the sample spacing set BY the distance to the line.

Requirement: spacing << d, where d = sigma - 1/2. Use spacing = d/4, so the cost is 4*T/d.
At d = 1e-2 and T = 16 that is 6400 samples -- affordable. At d = 1e-3, 64000 -- the reach.

Run with the spacing rule enforced and REPORT it, and use the largest d still inside the
linear regime rather than the smallest.
"""
from mpmath import mp, mpf, mpc, zeta, quad, arg, log, pi, nstr
import time
mp.dps=20
T0=mpf(1)
def vert(sigma,T,NP):
    prev=None; darg=mpf(0)
    for i in range(NP+1):
        y=T0+(T-T0)*i/NP
        a=arg(zeta(mpc(sigma,y)))
        if prev is not None:
            dd=a-prev
            while dd>pi: dd-=2*pi
            while dd<-pi: dd+=2*pi
            darg+=dd
        prev=a
    return (log(abs(zeta(mpc(sigma,T))))-log(abs(zeta(mpc(sigma,T0))))) + 1j*darg
def horiz(y,a,b):
    return quad(lambda x: mp.diff(zeta,mpc(x,y))/zeta(mpc(x,y)), [a,b], maxdegree=8)
def count(sigma,T,d):
    NP=int(4*float(T-T0)/float(d))
    I = vert(mpf(2),T,NP) - vert(sigma,T,NP) + horiz(T,mpf(2),sigma) + horiz(T0,sigma,mpf(2))
    return mp.re(I/(2*mp.pi*1j)), NP
T=mpf(16); N=1
print("   spacing rule enforced: NP = 4*T/d ; T = 16, true count N = 1")
print("      d          NP        A(1/2+d)          time")
for d in (mpf('0.1'),mpf('0.03'),mpf('0.01')):
    t0=time.time()
    v,NP=count(mpf(1)/2+d,T,d)
    print("      %-10s %-9d %-17s %.1fs"%(nstr(d,4),NP,nstr(v,10),time.time()-t0),flush=True)
print()
print("   CONTROL at sigma = 0.45 (below the line) with the same rule: must give 1")
v,NP=count(mpf('0.45'),T,mpf('0.05'))
print("      NP=%d   count = %s"%(NP,nstr(v,10)),flush=True)
print()
print("DONE",flush=True)
