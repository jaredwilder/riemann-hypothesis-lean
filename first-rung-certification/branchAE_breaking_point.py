"""RQ32: push the crowding FAR past the tested range and LOCATE the breaking point.
K811 applied: contour fixed and shown; precision fixed and shown; only n varies.
PRICED FIRST (SC30): cost per row ~ NP * n evaluations. NP=400, n up to 4096 -> 1.6M ops. Seconds.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
import time
def count(dps,rts,c,R,NP):
    mp.dps=dps
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in rts)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
R=mpf(1); C=mpc(0,0); DPS=8; NP=400
print("   FIXED: contour center 0 radius 1, precision %d digits, samples %d  (K811: shown)"%(DPS,NP))
print("   VARIED: n only")
print("      n        spacing      expected    got            err          ok?    time")
for n in (128,256,512,1024,2048,4096):
    t0=time.time()
    mp.dps=50
    s=mpf(2)/(n+1)
    rts=[-1+s*(i+1) for i in range(n)]
    v=count(DPS,rts,C,R,NP)
    err=abs(mp.re(v)-n)
    print("      %-8d %-12s %-11d %-14s %-12s %-6s %.1fs"%(n,nstr(s,4),n,nstr(mp.re(v),8),nstr(err,6),"yes" if err<mpf('0.4') else "BREAK",time.time()-t0),flush=True)
mp.dps=30
print()
print("   READING: the n where 'BREAK' first appears is the breaking point. Its ABSENCE across")
print("   a 32x extension of the range is evidence of a true bound, not proof of one.")
print()
print("DONE",flush=True)
