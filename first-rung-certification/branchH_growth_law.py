"""BN161: CHARACTERIZE the roughness growth. Is it log, or a power?
K811: height only. Both normalizations printed so neither is chosen after the fact.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero, zeta, diff, log
import time
mp.dps=18
half=mpf(1)/2; w=mpf('0.3')
def rough(a,b,NP=100):
    m=mpf(0)
    for k in range(NP):
        t=(mpf(k)+half)/NP
        z=a+(b-a)*t
        try: v=abs(diff(zeta,z)/zeta(z))
        except Exception: v=mpf('inf')
        if v>m: m=v
    return m
print("   vertical roughness vs height; BOTH normalizations printed (no post hoc choice)")
print("      j      gamma      rough     rough/log(g)   rough/g^0.25")
t0=time.time()
for j in (10,40,100,200,400,800):
    try:
        g0=mp.im(zetazero(j)); g1=mp.im(zetazero(j+1)); g2=mp.im(zetazero(j+10)); g3=mp.im(zetazero(j+11))
    except Exception as e:
        print("      %-6d ABORT %s"%(j,e)); break
    lo=(g0+g1)/2; hi=(g2+g3)/2
    r=rough(mpc(half-w,lo),mpc(half-w,hi))
    print("      %-6d %-10s %-9s %-14s %s"%(j,nstr(g0,7),nstr(r,6),nstr(r/log(g0),6),nstr(r/g0**mpf('0.25'),6)),flush=True)
print("   %.1fs"%(time.time()-t0),flush=True)
print()
print("   READING: the column that settles names the law; if neither settles, five points cannot")
print("   determine it and the campaign says so.")
print()
print("DONE",flush=True)
