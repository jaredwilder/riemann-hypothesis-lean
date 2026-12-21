"""BN59: is the analytic total N(T) computable RIGOROUSLY, not just to 15 digits?

N(T) = theta(T)/pi + 1 + S(T).  theta is an explicit elementary function -- rigorous by interval
arithmetic on its closed form.  The whole difficulty is S(T) = (1/pi) arg zeta(1/2+iT), which is
what the campaign has been computing by path accumulation (not rigorous).

BUT N(T) is an INTEGER. So we do not need S(T) accurately -- we need only to know N(T) to better
than 1/2. That is a far weaker demand, and it is met if |S(T)| is bounded below 1/2 minus the
theta remainder... which is FALSE in general (S(T) is unbounded).

So test the honest question: how large does |S(T)| get in the campaign's own range, and does
the integer rounding of theta/pi + 1 + S ever come close to a half-integer boundary, where
any error in S flips the answer?

PRICED FIRST (SC30): theta is elementary, S from the campaign's accumulation. ~50 heights.
"""
from mpmath import mp, mpf, mpc, zeta, arg, pi, nstr
import time
mp.dps=20
def S(T):
    NP=1500; prev=None; d=mpf(0)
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
print("   N(T) = theta(T)/pi + 1 + S(T); how close does it come to a half-integer?")
print("      T        S(T)              N(T)            dist to half-int")
worst=None
t0=time.time()
for T in [mpf(x) for x in (20,40,60,80,100,120,140,160,180,200)]:
    s=S(T); N=mp.siegeltheta(T)/pi+1+s
    frac=N-mp.floor(N)
    dist=abs(frac-mpf('0.5'))
    dist=min(dist, abs(frac), abs(1-frac))
    dh=abs(frac-mpf('0.5'))
    if worst is None or dh<worst[0]: worst=(dh,T,N)
    print("      %-8s %-17s %-15s %s"%(nstr(T,5),nstr(s,10),nstr(N,12),nstr(dh,6)),flush=True)
print()
print("   closest approach to a half-integer boundary: %s at T=%s (N=%s)"%(nstr(worst[0],6),nstr(worst[1],5),nstr(worst[2],12)),flush=True)
print("   total %.1fs"%(time.time()-t0),flush=True)
print()
print("   READING: the rounding is safe only if the error in S is smaller than that margin.")
print()
print("DONE",flush=True)
