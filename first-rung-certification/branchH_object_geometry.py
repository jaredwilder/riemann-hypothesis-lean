"""BN159: does the OBJECT's geometry keep the contour away from the crowding direction?
The object's zeros crowd ALONG the critical line (vertically, spacing 2pi/log T). A
reflection-closed box has VERTICAL sides at Re = 1/2 +- w, parallel to the line, at distance w.
Its HORIZONTAL sides at Im = T0 and T1 CUT ACROSS the line and must pass BETWEEN two zeros --
clearance there is half the local spacing, which SHRINKS.
So the geometry is mixed: vertical sides keep a fixed distance w, horizontal sides do not.
MEASURE which side dominates the cost, on the real ordinates.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero, zeta, diff
import time
mp.dps=20
t0=time.time()
G=[mp.im(zetazero(j)) for j in range(1,41)]
print("   %d ordinates in %.1fs"%(len(G),time.time()-t0),flush=True)
half=mpf(1)/2
def side_cost(a,b,NP):
    """max |zeta'/zeta| along a segment: the integrand's roughness sets the sample need"""
    m=mpf(0)
    for k in range(NP):
        t=(mpf(k)+half)/NP
        z=a+(b-a)*t
        try:
            v=abs(diff(zeta,z)/zeta(z))
        except Exception:
            v=mpf('inf')
        if v>m: m=v
    return m
w=mpf('0.3')
print()
print("   integrand roughness per side of a reflection-closed box around ordinates 10..20")
print("      side                              max |zeta'/zeta|   clearance")
lo=(G[9]+G[8])/2; hi=(G[19]+G[20])/2
vert_a=mpc(half-w,lo); vert_b=mpc(half-w,hi)
horz_a=mpc(half-w,lo); horz_b=mpc(half+w,lo)
mv=side_cost(vert_a,vert_b,200)
mh=side_cost(horz_a,horz_b,200)
gapmid=min(abs(lo-g) for g in G)
print("      VERTICAL  Re=1/2-w, Im in [lo,hi]     %-18s %s"%(nstr(mv,8),nstr(w,6)),flush=True)
print("      HORIZONTAL Im=lo, Re in [1/2-w,1/2+w] %-18s %s"%(nstr(mh,8),nstr(gapmid,6)),flush=True)
print()
print("   local zero spacing near ordinate 10: %s ; half of it: %s"%(nstr(G[10]-G[9],6),nstr((G[10]-G[9])/2,6)),flush=True)
print()
print("   READING: if the HORIZONTAL side's roughness is the larger, the cost is set by the")
print("   shrinking clearance and the object's geometry does NOT have the favourable form.")
print()
print("DONE",flush=True)
