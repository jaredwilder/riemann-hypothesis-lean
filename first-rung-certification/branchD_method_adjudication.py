"""SA13: adjudicate the two edge methods. Third party = a height where the FULL count is known.

Use the complete contour with each method and compare against the exact zero count. At T=30 the
count is 3; whichever method's full contour returns 3 is the correct one.
"""
from mpmath import mp, mpf, mpc, zeta, quad, arg, log, pi, nstr
mp.dps=25
T0=mpf(1)
def dlog(s): return mp.diff(zeta,s)/zeta(s)
def vert_quad(sigma,T,seg,DEG):
    I=mpf(0)*1j
    ys=[T0+(T-T0)*i/seg for i in range(seg+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: dlog(mpc(sigma,y))*1j, [a,b], maxdegree=DEG)
    return I
def vert_log(sigma,T,NP):
    prev=None; darg=mpf(0)
    for i in range(NP+1):
        y=T0+(T-T0)*i/NP
        a=arg(zeta(mpc(sigma,y)))
        if prev is not None:
            d=a-prev
            while d>pi: d-=2*pi
            while d<-pi: d+=2*pi
            darg+=d
        prev=a
    return (log(abs(zeta(mpc(sigma,T))))-log(abs(zeta(mpc(sigma,T0))))) + 1j*darg
def horiz(y,a,b,DEG=8):
    return quad(lambda x: dlog(mpc(x,y)), [a,b], maxdegree=DEG)
sg=mpf('0.45'); T=mpf(30); TRUE=3
print("   full contour at sigma=0.45, T=30 : TRUE count = 3")
for lab,vfun in (("quadrature", lambda s: vert_quad(s,T,4,8)),
                 ("log-accum",  lambda s: vert_log(s,T,2000))):
    I = vfun(mpf(2)) - vfun(sg) + horiz(T,mpf(2),sg) + horiz(T0,sg,mpf(2))
    v = mp.re(I/(2*mp.pi*1j))
    print("      %-12s count = %-18s  error %s"%(lab,nstr(v,10),nstr(abs(v-TRUE),6)),flush=True)
print()
print("   (the vertical edges enter with opposite orientation: right edge up, left edge down)")
print()
print("DONE",flush=True)
