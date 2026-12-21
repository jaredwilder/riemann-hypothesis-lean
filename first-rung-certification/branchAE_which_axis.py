"""BN96: WHICH of precision and sampling binds? Separate them (K811: one variable at a time).
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
def count(dps,rts,c,R,NP):
    mp.dps=dps
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in rts)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
R=mpf(1); C=mpc(0,0)
def mk(n):
    mp.dps=60
    s=mpf(2)/(n+1)
    return [-1+s*(i+1) for i in range(n)]
print("   ARM 1: precision VARIED, sampling FIXED at 400   (n=1024, expected 1024)")
print("      digits    got             err")
r=mk(1024)
for d in (8,15,25,40):
    v=count(d,r,C,R,400); print("      %-9d %-15s %s"%(d,nstr(mp.re(v),9),nstr(abs(mp.re(v)-1024),6)),flush=True)
print()
print("   ARM 2: sampling VARIED, precision FIXED at 8 digits   (n=1024, expected 1024)")
print("      samples   got             err")
for NP in (400,1600,6400,25600):
    v=count(8,r,C,R,NP); print("      %-9d %-15s %s"%(NP,nstr(mp.re(v),9),nstr(abs(mp.re(v)-1024),6)),flush=True)
mp.dps=30
print()
print("   READING: the arm whose error FALLS is the binding one.")
print()
print("DONE",flush=True)
