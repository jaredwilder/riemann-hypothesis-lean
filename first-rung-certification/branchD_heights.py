"""K670: run the working extraction at heights where MANY zeros contribute."""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
import time
mp.dps=30
DEG=8; T0=mpf(1)
def dlog(s): return mp.diff(zeta,s)/zeta(s)
def count(sigma,T,seg):
    I=mpf(0)*1j
    ys=[T0+(T-T0)*i/seg for i in range(seg+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: dlog(mpc(mpf(2),y))*1j, [a,b], maxdegree=DEG)
        I+= quad(lambda y: dlog(mpc(sigma,y))*1j, [b,a], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T)), [mpf(2),sigma], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T0)), [sigma,mpf(2)], maxdegree=DEG)
    return mp.re(I/(2*mp.pi*1j))
d=mpf('1e-5')
print("   extraction at d = 1e-5, R = N - 2*(2A(1/2+d/2) - A(1/2+d)) ; RH says R = 0")
print("      T      N    A_ext              R                   time")
for T,seg,N in ((mpf(16),2,1),(mpf(30),4,3),(mpf(50),6,10),(mpf(75),8,21)):
    t0=time.time()
    a1=count(mpf(1)/2+d,T,seg); a2=count(mpf(1)/2+d/2,T,seg)
    ae=2*a2-a1; R=mpf(N)-2*ae
    print("      %-6s %-4d %-18s %-19s %.1fs"%(nstr(T,4),N,nstr(ae,12),nstr(R,10),time.time()-t0),flush=True)
print()
print("DONE",flush=True)
