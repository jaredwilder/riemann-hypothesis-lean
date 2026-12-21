"""K651: the readings, with the cost cut.

The only edge that changes with sigma is the LEFT vertical edge plus the two horizontal edges'
endpoints. The right edge at Re=2 is IDENTICAL for every sigma -- compute it once.
Also drop to T=30 where the control already passes at 4.4e-8, and read there first.
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
mp.dps=25
DEG=8; SEG=4; T0=mpf(1)
def dlog(s): return mp.diff(zeta,s)/zeta(s)
def right_edge(T):
    I=mpf(0)*1j
    ys=[T0+(T-T0)*i/SEG for i in range(SEG+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: dlog(mpc(mpf(2),y))*1j, [a,b], maxdegree=DEG)
    return I
def count(sigma,T,RE):
    I=RE
    ys=[T0+(T-T0)*i/SEG for i in range(SEG+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: dlog(mpc(sigma,y))*1j, [b,a], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T)), [mpf(2),sigma], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T0)), [sigma,mpf(2)], maxdegree=DEG)
    return mp.re(I/(2*mp.pi*1j))
T=mpf(30)
RE=right_edge(T)
print("   right edge computed once, reused for every abscissa; T = 30",flush=True)
print("      sigma      count            nearest int   |count - int|   RH says")
print("      --- control (true 3) ---",flush=True)
for sg in (mpf('0.4'),mpf('0.45')):
    v=count(sg,T,RE); print("      %-10s %-16s %-13d %-15s 3"%(nstr(sg,5),nstr(v,10),int(mp.nint(v)),nstr(abs(v-mp.nint(v)),4)),flush=True)
print("      --- readings right of the line (true 0 under RH) ---",flush=True)
for sg in (mpf('0.501'),mpf('0.51'),mpf('0.55'),mpf('0.6'),mpf('0.75'),mpf('0.9')):
    v=count(sg,T,RE); print("      %-10s %-16s %-13d %-15s 0"%(nstr(sg,5),nstr(v,10),int(mp.nint(v)),nstr(abs(v-mp.nint(v)),4)),flush=True)
print()
print("DONE",flush=True)
