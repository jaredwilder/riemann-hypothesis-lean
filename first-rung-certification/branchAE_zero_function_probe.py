"""BN124: is there a witness whose CROSS terms respond to the margin?

K887 showed the discriminant's cross terms are margin-blind because each cross factor
(z_k - a +- i*im) pairs with its conjugate to give |z_k - a|^2 + im^2 -- a term whose margin
dependence is SECOND order and swamped by |z_k - a|^2.

A witness whose cross terms respond must be SINGULAR as the pair approaches the axis. The
canonical one: the RESOLVENT / Cauchy transform sum  S = sum_k 1/(z_k - a)  evaluated AT the
pair's location -- but that presupposes the location again.

The location-free version: the SECOND moment of the log-derivative over a fixed contour,
  M = (1/2pi i) INT (H'/H)^2 dz
which weights every zero and whose value changes at FIRST order when a zero leaves the axis.
TEST: does M respond to the margin at first order, and do the cross terms carry that response?
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
import random
mp.dps=40
def M2(rts,c,R,NP):
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        ld=sum(1/(z-r) for r in rts)
        tot+= ld*ld*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
n=8
random.seed(2)
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
c0=mpf(random.uniform(2,8))
C=mpc(5,0); R=mpf(20)
print("   second moment M of the log-derivative on a FIXED contour (K811: margin only)")
print("      im           M(complex)              M(real partner)         difference    order")
d0=min(abs(c0-x) for x in base); e=d0/4
prev=None
for ims in ('0.1','0.03','0.01','0.003','0.001'):
    im=mpf(ims)
    rc=[mpc(x,0) for x in base]+[mpc(c0,im),mpc(c0,-im)]
    rr=[mpc(x,0) for x in base]+[mpc(c0-e,0),mpc(c0+e,0)]
    a=M2(rc,C,R,600); b=M2(rr,C,R,600)
    d=abs(a-b)
    o="" if prev is None else nstr(mp.log(d/prev)/mp.log(mpf(ims)/prevm),4)
    print("      %-12s %-23s %-23s %-13s %s"%(ims,nstr(mp.re(a),10),nstr(mp.re(b),10),nstr(d,6),o),flush=True)
    prev=d; prevm=mpf(ims)
print()
print("   READING: a difference ORDER near 2 is second-order (margin-blind like the");
print("   discriminant). An order near 0 or 1 means the cross terms DO respond.")
print()
print("DONE",flush=True)
