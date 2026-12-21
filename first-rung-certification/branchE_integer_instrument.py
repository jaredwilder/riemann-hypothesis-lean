"""BN57: an instrument of a DIFFERENT SHAPE -- one whose certified distance is not a height
over a sample count.

Every sampling instrument certifies d = 4T/N > 0 forever (K710). The escape is an instrument
whose output is not a distance at all but an INTEGER read exactly.

Turing's method does this: N(T) is an integer, and the count of zeros ON the line up to T is an
integer obtained by SIGN CHANGES of the real function Z(t) -- no distance, no strip. If the two
integers AGREE, every zero below T is on the line EXACTLY, not within d.

PRICED FIRST (SC30): Z evaluations are one zeta evaluation each, ~0.14 ms. A sign-change scan of
[0,T] at step h costs T/h evaluations. T=50, h=0.02 -> 2500 evals -> 0.35s. Cheap.

MEASURE: does the sign-change count equal the argument-principle count, and is the agreement
EXACT (integer = integer) rather than within a tolerance?
"""
from mpmath import mp, mpf, mpc, zeta, siegelz, arg, log, pi, quad, nstr
import time
mp.dps=15
def sign_changes(T,h):
    n=int(T/h); prev=None; c=0; t=mpf(0)
    for i in range(n+1):
        t=mpf(i)*h
        if t<1e-9: t=mpf('0.001')
        v=siegelz(t)
        if prev is not None and v*prev<0: c+=1
        prev=v
    return c
def NT_argprinciple(T):
    # N(T) = theta(T)/pi + 1 + S(T);  S(T) = (1/pi) arg zeta(1/2+iT) by continuation
    th=mp.siegeltheta(T)
    NP=4000; prev=None; darg=mpf(0)
    for i in range(NP+1):
        s=mpc(mpf(2)-mpf('1.5')*i/NP, T)
        a=arg(zeta(s))
        if prev is not None:
            d=a-prev
            while d>pi: d-=2*pi
            while d<-pi: d+=2*pi
            darg+=d
        prev=a
    return th/pi + 1 + darg/pi
print("   INTEGER instrument: sign changes of Z vs the argument-principle count")
print("      T       sign changes   N(T) analytic        rounded   EXACT match?   time")
for T in (25,50,100):
    t0=time.time()
    sc=sign_changes(mpf(T),mpf('0.02'))
    na=NT_argprinciple(mpf(T))
    r=int(mp.nint(na))
    print("      %-7d %-14d %-20s %-9d %-14s %.1fs"%(T,sc,nstr(na,10),r,"YES" if sc==r else "NO",time.time()-t0),flush=True)
print()
print("   READING: sc == r means every zero below T is ON the line exactly -- an INTEGER")
print("   statement with no distance in it, so K710's ceiling does not apply.")
print()
print("DONE",flush=True)
