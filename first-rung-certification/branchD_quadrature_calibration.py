"""K647: get the control's error below 1/2.

Three standard levers, applied together:
  1. raise working precision (the log-derivative is delicate)
  2. increase quadrature degree on each edge
  3. split the long vertical edges into segments so the adaptive rule resolves each oscillation

Report the CONTROL error at every setting; admit nothing until it is below 1/2.
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
def count(sigma,T,T0,dps,deg,seg):
    mp.dps=dps
    f=lambda s: mp.diff(zeta,s)/zeta(s)
    I=mpf(0)*1j
    ys=[T0+(T-T0)*i/seg for i in range(seg+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: f(mpc(mpf(2),y))*1j, [a,b], maxdegree=deg)
        I+= quad(lambda y: f(mpc(sigma,y))*1j, [b,a], maxdegree=deg)
    I+= quad(lambda x: f(mpc(x,T)), [mpf(2),sigma], maxdegree=deg)
    I+= quad(lambda x: f(mpc(x,T0)), [sigma,mpf(2)], maxdegree=deg)
    return mp.re(I/(2*mp.pi*1j))
print("   CONTROL at sigma=0.45, T=50: true count is 10 (all zeros below 50 are to the right of 0.45)")
print("      dps  deg  segs   count          error      admitted (<0.5)?")
for dps,deg,seg in ((15,6,1),(25,8,4),(30,10,10),(40,12,20)):
    try:
        v=count(mpf('0.45'),mpf(50),mpf(1),dps,deg,seg)
        e=abs(v-10)
        print("      %-4d %-4d %-6d %-14s %-10s %s"%(dps,deg,seg,nstr(v,8),nstr(e,4),"YES" if e<0.5 else "no"),flush=True)
    except Exception as ex:
        print("      %-4d %-4d %-6d failed: %s"%(dps,deg,seg,str(ex)[:40]),flush=True)
print()
print("DONE",flush=True)
