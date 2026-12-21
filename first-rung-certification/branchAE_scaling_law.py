"""BN97: how must the SAMPLE COUNT scale with the crowding?
K811: n varied, precision fixed at 8, contour fixed. Find minimum NP for err < 0.4 by doubling.
PRICED (SC30): cost ~ NP*n; worst row n=1024 with NP up to ~12800 -> 13M ops. Use n<=1024.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
import time
def count(rts,c,R,NP):
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in rts)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return mp.re(tot/(2*pi*mpc(0,1)))
R=mpf(1); C=mpc(0,0)
print("   FIXED: contour (0,1), precision 8 digits   VARIED: n only   (K811)")
print("      n       spacing     min NP for err<0.4     NP/n      time")
mp.dps=8
for n in (32,64,128,256,512,1024):
    t0=time.time()
    mp.dps=40
    s=mpf(2)/(n+1); rts=[-1+s*(i+1) for i in range(n)]
    mp.dps=8
    NP=50; best=None
    while NP<=40000:
        if abs(count(rts,C,R,NP)-n)<mpf('0.4'): best=NP; break
        NP*=2
    print("      %-7d %-11s %-22s %-9s %.1fs"%(n,nstr(s,4),best,nstr(mpf(best)/n,5) if best else "-",time.time()-t0),flush=True)
mp.dps=30
print()
print("   READING: a CONSTANT NP/n means the cost is linear in the number of zeros -- which for")
print("   the object is linear in T log T, a polynomial cost and not a bounded one.")
print()
print("DONE",flush=True)
