"""OB21, SYMBOLIC SCREEN FIRST (SA15 law).

Candidate: an ORDER-dependent functional. Sort the roots by real part and weight the k-th by w_k:
    F = sum_k w_k * g(z_(k))
For a real pair a+-s: sorted gives a-s then a+s, weights w_j, w_{j+1}.
For a conjugate pair a+-is: BOTH have real part a, so the sort CANNOT separate them and the
weights are assigned by the tie-break.

HAND COMPUTATION, g(z)=z, weights w and w' on the two members:
   real:     w(a-s) + w'(a+s) = (w+w')a + (w'-w)s        -- FIRST ORDER in s
   complex:  w(a) + w'(a) + i s (w' - w)                 -- real part (w+w')a, NO s term
   difference in the REAL PART = (w'-w) s                -- FIRST ORDER, nonzero iff w != w'

That is first order. The symmetric floor is beaten BECAUSE unequal weights break the symmetry.
VERIFY the hand result numerically before believing it.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=40
a=mpf(3); w=mpf(1); wp=mpf(2)
print("   SYMBOLIC SCREEN (SA15): predicted real-part difference = (w'-w)*s = %s * s"%nstr(wp-w,6))
print("      s            real F          complex F       |diff real part|   predicted (w'-w)s")
for ss in ('0.1','0.01','0.001','0.0001','0.00001'):
    s=mpf(ss)
    rl = w*(a-s) + wp*(a+s)
    cx = w*mpc(a,s) + wp*mpc(a,-s)
    d  = abs(mp.re(cx) - rl)
    print("      %-12s %-15s %-15s %-18s %s"%(ss,nstr(rl,10),nstr(mp.re(cx),10),nstr(d,8),nstr((wp-w)*s,8)),flush=True)
print()
print("   CONTROL: equal weights must give ZERO difference (the symmetric case)")
for ss in ('0.1','0.001'):
    s=mpf(ss)
    rl = w*(a-s) + w*(a+s); cx = w*mpc(a,s) + w*mpc(a,-s)
    print("      w=w'=%s  s=%-9s  |diff| = %s"%(nstr(w,3),ss,nstr(abs(mp.re(cx)-rl),6)),flush=True)
print()
print("   READING: first-order difference with unequal weights and exactly zero with equal ones")
print("   confirms the escape is the ORDERING, not the weight values.")
print()
print("DONE",flush=True)
