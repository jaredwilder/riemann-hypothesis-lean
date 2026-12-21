"""K720: the margin at heights chosen RELATIVE TO THE ZEROS, not on a uniform grid.

N(T) jumps by 1 at each zero. So N(T) - integer sweeps the whole [0,1) between consecutive
zeros and the boundary IS crossed. The question the grid could not answer: does branch E need
the margin at ARBITRARY T, or only at T chosen AWAY from zeros?

It needs only the latter -- the instrument is free to pick its own T. So the right measurement
is: pick T at the MIDPOINT between consecutive zeros, and read the margin there.

PRICED FIRST (SC30): 8 zero ordinates + 7 midpoints x one S evaluation each. Under 60s.
"""
from mpmath import mp, mpf, mpc, zeta, zetazero, arg, pi, nstr
import time
mp.dps=20
def S(T):
    NP=1200; prev=None; d=mpf(0)
    for i in range(NP+1):
        s=mpc(mpf(2)-mpf('1.5')*i/NP,T)
        a=arg(zeta(s))
        if prev is not None:
            x=a-prev
            while x>pi: x-=2*pi
            while x<-pi: x+=2*pi
            d+=x
        prev=a
    return d/pi
g=[mp.im(zetazero(j)) for j in range(1,10)]
print("   margin at MIDPOINTS between consecutive zeros (the instrument picks its own T)")
print("      j    midpoint T     N(T)            frac        dist to half-int")
t0=time.time(); worst=None
for j in range(len(g)-1):
    T=(g[j]+g[j+1])/2
    N=mp.siegeltheta(T)/pi+1+S(T)
    fr=N-mp.floor(N); dh=abs(fr-mpf('0.5'))
    if worst is None or dh<worst[0]: worst=(dh,T)
    print("      %-4d %-14s %-15s %-11s %s"%(j+1,nstr(T,8),nstr(N,12),nstr(fr,6),nstr(dh,6)),flush=True)
print()
print("   also the WORST case: T just after a zero (T = g + 1%% of the gap)")
worst2=None
for j in range(len(g)-1):
    T=g[j]+(g[j+1]-g[j])/100
    N=mp.siegeltheta(T)/pi+1+S(T)
    fr=N-mp.floor(N); dh=abs(fr-mpf('0.5'))
    if worst2 is None or dh<worst2[0]: worst2=(dh,T,fr)
print("      worst margin just after a zero: %s at T=%s (frac %s)"%(nstr(worst2[0],6),nstr(worst2[1],8),nstr(worst2[2],6)),flush=True)
print("      worst margin at midpoints:      %s at T=%s"%(nstr(worst[0],6),nstr(worst[1],8)),flush=True)
print("   %.1fs"%(time.time()-t0),flush=True)
print()
print("DONE",flush=True)
