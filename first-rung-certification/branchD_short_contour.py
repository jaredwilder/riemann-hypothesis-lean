"""K656: a quadrature with a DIFFERENT error profile.

The degradation comes from the left edge running parallel to, and near, the line of poles.
A contour need not be a rectangle. Deform the left edge into an ARC that stays a fixed distance
from every zero: since the zeros lie ON Re=1/2, any path in Re>1/2 has distance (sigma-1/2) to
the line -- the geometry cannot be improved for a path at abscissa sigma.

BUT the integrand's difficulty is not the distance alone: it is the number of poles the edge
runs past. Shortening the edge (smaller T) reduces that count. So the error profile in sigma at
FIXED small T should be far better.

TEST: hold T small and push sigma to the line, reporting the distance-to-integer.
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
mp.dps=25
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
print("   SHORT contour, T = 16 (below the first zero at 14.13? no -- just above it)")
print("   control: exactly ONE zero below T=16, so sigma<1/2 must give 1")
for sg,lab in ((mpf('0.45'),"control"),(mpf('0.501'),"reading"),(mpf('0.5001'),"reading"),(mpf('0.50001'),"reading")):
    v=count(sg,mpf(16),2)
    print("      sigma=%-9s %-10s %-16s nearest %d   dist %s"%(nstr(sg,6),lab,nstr(v,10),int(mp.nint(v)),nstr(abs(v-mp.nint(v)),4)),flush=True)
print()
print("   READING: if the distance-to-integer stays tiny as sigma -> 1/2 at SHORT T, the error")
print("   profile is driven by the NUMBER of poles passed, not by the distance to the line.")
print()
print("DONE",flush=True)
