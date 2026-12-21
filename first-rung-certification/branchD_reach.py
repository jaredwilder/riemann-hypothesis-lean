"""BN51: push the certified reach. Cost = 4T/d samples. Budget ~100k samples per reading.
So at T=30, d = 4*29/100000 = 1.2e-3. At T=50, d = 2e-3. Report what each height certifies.
Use a cheap zeta: at 15 digits mpmath's zeta is the cost driver, so time one call first.
"""
from mpmath import mp, mpf, mpc, zeta, quad, arg, log, pi, nstr
import time
mp.dps=15
T0=mpf(1)
t0=time.time()
for _ in range(200): zeta(mpc(mpf('0.5'),mpf(10)))
per=(time.time()-t0)/200
print("   one zeta evaluation: %.4f ms   -> %d evaluations in 60 s"%(per*1000,int(60/per)),flush=True)
BUDGET=int(45/per)
def vert(sigma,T,NP):
    prev=None; darg=mpf(0); step=(T-T0)/NP
    for i in range(NP+1):
        a=arg(zeta(mpc(sigma,T0+step*i)))
        if prev is not None:
            dd=a-prev
            while dd>pi: dd-=2*pi
            while dd<-pi: dd+=2*pi
            darg+=dd
        prev=a
    return (log(abs(zeta(mpc(sigma,T))))-log(abs(zeta(mpc(sigma,T0))))) + 1j*darg
def horiz(y,a,b):
    return quad(lambda x: mp.diff(zeta,mpc(x,y))/zeta(mpc(x,y)), [a,b], maxdegree=6)
print("   budget %d evaluations per edge; d = 4*(T-1)/NP"%BUDGET,flush=True)
print("      T      NP        d certified      count            time")
for T in (mpf(16),mpf(30),mpf(50)):
    NP=BUDGET//2
    d=4*(T-T0)/NP
    sg=mpf(1)/2+d
    t0=time.time()
    I = vert(mpf(2),T,NP) - vert(sg,T,NP) + horiz(T,mpf(2),sg) + horiz(T0,sg,mpf(2))
    v=mp.re(I/(2*mp.pi*1j))
    print("      %-6s %-9d %-16s %-16s %.1fs"%(nstr(T,4),NP,nstr(d,6),nstr(v,8),time.time()-t0),flush=True)
print()
print("DONE",flush=True)
