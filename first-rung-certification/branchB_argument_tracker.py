"""K562's discharge: a continuous ARGUMENT TRACKER.

S(T) = (1/pi) * arg zeta(1/2+iT), continued continuously from arg zeta(2) = 0 along
  2 -> 2+iT -> 1/2+iT.
Track the argument by accumulating small increments, never by taking a principal value.

Then N(T) = theta(T)/pi + 1 + S(T) is EXACT (up to the tracker's own resolution), and by K560
any computation to better than 1/2 pins the integer.

Calibrate (K517) against the known count: 29 zeros below T=100 is standard.
"""
from mpmath import mp, mpf, mpc, zeta, siegeltheta, pi, arg, nstr
mp.dps=25
def track_arg(T, NH=400, NV=400):
    # leg 1: 2 -> 2+iT   ; leg 2: 2+iT -> 1/2+iT
    tot=mpf(0); prev=None
    pts=[mpc(2, T*i/NH) for i in range(NH+1)]
    pts+= [mpc(2-(mpf(3)/2)*i/NV, T) for i in range(1,NV+1)]
    for z in pts:
        v=zeta(z)
        a=arg(v)
        if prev is not None:
            d=a-prev
            while d> pi: d-=2*pi
            while d<-pi: d+=2*pi
            tot+=d
        prev=a
    return tot/pi
print("      T       theta/pi+1        S(T) tracked      N(T)=sum       nearest int   dist to int")
for T in (35,75,100,120,180):
    T=mpf(T)
    m=siegeltheta(T)/pi+1
    S=track_arg(T)
    N=m+S
    ni=int(mp.nint(N))
    print("      %-7s %-17s %-17s %-14s %4d          %s"
          %(nstr(T,4),nstr(m,10),nstr(S,10),nstr(N,12),ni,nstr(abs(N-ni),6)),flush=True)
print()
print("   CALIBRATION: the standard count below T=100 is 29 and below T=180 is 69.")
print("   A tracker that reproduces those, with distance to the integer well under 1/2, is")
print("   the route's missing piece.")
print()
print("DONE",flush=True)
