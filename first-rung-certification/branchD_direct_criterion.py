"""K686: run the informative regime under the spacing rule. T = 16, d = 1e-3 and 5e-4.
Cost NP = 4T/d = 64000 and 128000. Use lower precision (15 digits) since the accumulation
needs only the argument's continuity, not many digits.
"""
from mpmath import mp, mpf, mpc, zeta, quad, arg, log, pi, nstr
import time
mp.dps=15
T0=mpf(1)
def vert(sigma,T,NP):
    prev=None; darg=mpf(0)
    step=(T-T0)/NP
    for i in range(NP+1):
        y=T0+step*i
        a=arg(zeta(mpc(sigma,y)))
        if prev is not None:
            dd=a-prev
            while dd>pi: dd-=2*pi
            while dd<-pi: dd+=2*pi
            darg+=dd
        prev=a
    return (log(abs(zeta(mpc(sigma,T))))-log(abs(zeta(mpc(sigma,T0))))) + 1j*darg
def horiz(y,a,b):
    return quad(lambda x: mp.diff(zeta,mpc(x,y))/zeta(mpc(x,y)), [a,b], maxdegree=6)
T=mpf(16); N=1
RE_cache={}
def count(sigma,d):
    NP=int(4*float(T-T0)/float(d))
    if NP not in RE_cache: RE_cache[NP]=vert(mpf(2),T,NP)
    I = RE_cache[NP] - vert(sigma,T,NP) + horiz(T,mpf(2),sigma) + horiz(T0,sigma,mpf(2))
    return mp.re(I/(2*mp.pi*1j)), NP
print("   informative regime, T = 16, N = 1, spacing rule NP = 4T/d")
print("      d          NP        A                  R = N - 2A       time")
for d in (mpf('1e-3'),):
    t0=time.time()
    v,NP=count(mpf(1)/2+d,d)
    print("      %-10s %-9d %-18s %-16s %.1fs"%(nstr(d,4),NP,nstr(v,10),nstr(mpf(N)-2*v,8),time.time()-t0),flush=True)
    t0=time.time()
    v2,NP2=count(mpf(1)/2+d/2,d/2)
    print("      %-10s %-9d %-18s %-16s %.1fs"%(nstr(d/2,4),NP2,nstr(v2,10),nstr(mpf(N)-2*v2,8),time.time()-t0),flush=True)
    ae=2*v2-v
    print("      Richardson A_ext = %-18s   R = %s"%(nstr(ae,10),nstr(mpf(N)-2*ae,10)),flush=True)
print()
print("DONE",flush=True)
