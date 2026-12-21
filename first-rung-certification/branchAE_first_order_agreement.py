"""K893's discharge condition: a comparison whose REAL partner also collapses to a double root
as the margin vanishes -- isolating COMPLEXITY from POSITION.

Take the pair as a +- s where s is REAL (partner) or s = i*t (complex). Both collapse to a double
root at a as s -> 0. Then ANY difference that survives s -> 0 is pure complexity.

SA15: hand-check first. For f(z) = 1/(z-x0), with u = a - x0:
   real pair  s:   1/(u+s) + 1/(u-s) = 2u/(u^2 - s^2)
   complex    it:  1/(u+it) + 1/(u-it) = 2u/(u^2 + t^2)
   difference = 2u [ 1/(u^2+t^2) - 1/(u^2-t^2) ] = -4u t^2/(u^4 - t^4)  -> SECOND order in t.
So even the isolated comparison is second order. VERIFY that hand result, and then test whether
ANY weight can beat second order -- the answer being forced by the fact that the two
configurations agree to first order in s by construction.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=40
a=mpf(3); x0=mpf(2)
u=a-x0
print("   ISOLATED comparison: real pair a+-s vs complex pair a+-i*s (both -> double root)")
print("      s            real sum            complex sum         |diff|            predicted")
for ss in ('0.1','0.01','0.001','0.0001'):
    s=mpf(ss)
    rl=1/(mpc(a+s,0)-x0)+1/(mpc(a-s,0)-x0)
    cx=1/(mpc(a,s)-x0)+1/(mpc(a,-s)-x0)
    d=abs(cx-rl)
    pred=abs(4*u*s*s/(u**4-s**4))
    print("      %-12s %-19s %-19s %-17s %s"%(ss,nstr(mp.re(rl),10),nstr(mp.re(cx),10),nstr(d,8),nstr(pred,8)),flush=True)
print()
print("   and the SAME for the discriminant's own factor, which is first order in s^2 both ways")
for ss in ('0.1','0.001'):
    s=mpf(ss)
    print("      s=%-10s real own (2s)^2 = %-16s complex own (2is)^2 = %s"%(ss,nstr(4*s*s,8),nstr(-4*s*s,8)),flush=True)
print()
print("   READING: if |diff| matches the predicted second-order form, then ANY weight sees the")
print("   two configurations agreeing to first order, and second order is a FLOOR, not a choice.")
print()
print("DONE",flush=True)
