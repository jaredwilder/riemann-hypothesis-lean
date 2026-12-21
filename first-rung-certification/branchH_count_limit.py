"""BN173: the count escapes the dichotomy. Push it to ITS limit: how small a displacement can
the reflection count separate, with the contour FIXED and no tolerance written in?
K811: displacement only. SC35: the truth printed. Boundedness law: push to failure.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
mp.dps=40
half=mpf(1)/2
def model(dd):
    base=[mpc(half,mpf(1)),mpc(half,mpf(-1)),mpc(half,mpf(2)),mpc(half,mpf(-2))]
    if dd==0: return base+[mpc(half,mpf(4)),mpc(half,mpf(-4))],1
    z=mpc(half+dd,mpf(4))
    return base+[z,mp.conj(z),1-z,1-mp.conj(z)],2
def cnt(roots,c,R,NP):
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in roots)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return mp.re(tot/(2*pi*mpc(0,1)))
c=mpc(half,mpf(4)); R=mpf('0.5'); NP=200
print("   reflection count pushed to its limit; contour FIXED, NP=%d, 40 digits"%NP)
print("      d              TRUE   counted             correct?")
for e in (3,6,9,12,15,18,25,35):
    d=mpf(10)**(-e)
    rts,true=model(d)
    v=cnt(rts,c,R,NP)
    print("      1e-%-12d %-6d %-19s %s"%(e,true,nstr(v,10),"YES" if abs(v-true)<mpf('0.4') else "NO -- FAILS"),flush=True)
print()
print("   READING: the displacement at which it first fails is the count's true limit, and it is")
print("   set by the working precision, not by any tolerance the campaign chose.")
print()
print("DONE",flush=True)
