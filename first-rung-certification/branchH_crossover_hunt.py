"""BN160: LOCATE the crossover height where the horizontal side's roughness overtakes the
vertical's. K811: height the only variable; box width w FIXED at 0.3; both maxima printed.
Boundedness law: push until the crossover appears or the range is exhausted and say which.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero, zeta, diff
import time
mp.dps=18
half=mpf(1)/2; w=mpf('0.3')
def rough(a,b,NP=120):
    m=mpf(0)
    for k in range(NP):
        t=(mpf(k)+half)/NP
        z=a+(b-a)*t
        try: v=abs(diff(zeta,z)/zeta(z))
        except Exception: v=mpf('inf')
        if v>m: m=v
    return m
print("   crossover hunt: w FIXED at 0.3, height varies  (K811)")
print("      first index   gamma      spacing    vertical   horizontal   vert>horz?")
t0=time.time()
for j in (10,40,100,200,400):
    try:
        g0=mp.im(zetazero(j)); g1=mp.im(zetazero(j+1)); g2=mp.im(zetazero(j+10)); g3=mp.im(zetazero(j+11))
    except Exception as e:
        print("      %-13d ABORT: %s"%(j,e)); break
    lo=(g0+g1)/2; hi=(g2+g3)/2
    mv=rough(mpc(half-w,lo),mpc(half-w,hi))
    mh=rough(mpc(half-w,lo),mpc(half+w,lo))
    print("      %-13d %-10s %-10s %-10s %-12s %s"%(j,nstr(g0,7),nstr(g1-g0,6),nstr(mv,7),nstr(mh,7),"yes" if mv>mh else "NO -- CROSSOVER"),flush=True)
print("   %.1fs"%(time.time()-t0),flush=True)
print()
print("DONE",flush=True)
