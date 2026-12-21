"""BN128: is there anything OUTSIDE the two sealed identities?

Both seals concern functionals of the ZEROS. The escape they leave is a witness that is not a
function of the zeros at all -- i.e. one built from the function's VALUES rather than its roots.

SYMBOLIC SCREEN FIRST (SA15). Candidate: |H(x)| on the REAL axis (values, not roots).
For the model H(z) = (z-a)^2 + s^2 (conjugate pair) vs (z-a)^2 - s^2 (real pair):
    complex:  |H(x)| = (x-a)^2 + s^2   -> NEVER zero, minimum s^2 at x=a
    real:     |H(x)| = (x-a)^2 - s^2   -> ZERO at x = a +- s, sign CHANGES
The difference at x=a is 2s^2 -- second order AGAIN. BUT the SIGN CHANGE is a zeroth-order,
DISCRETE fact: the real case has a sign change on the axis and the complex case has none.

That is not a magnitude at all. TEST: does the sign-change count on the real axis separate them
at every margin, with no threshold?
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=40
def H(x,roots):
    p=mpc(1)
    for r in roots: p*= (x-r)
    return mp.re(p)
def sign_changes(roots,lo,hi,N):
    prev=None; c=0
    for i in range(N+1):
        x=lo+(hi-lo)*i/N
        v=H(x,roots)
        if prev is not None and v*prev<0: c+=1
        prev=v
    return c
n=6
random.seed(3)
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
a=mpf(5)
print("   SIGN CHANGES of H on the real axis: a DISCRETE, zeroth-order witness")
print("      s            real-pair count   complex-pair count   expected 6 vs 4   separates?")
for ss in ('0.5','0.1','0.01','0.001','0.0001','0.00001'):
    s=mpf(ss)
    rr=[mpc(x,0) for x in base]+[mpc(a-s,0),mpc(a+s,0)]
    rc=[mpc(x,0) for x in base]+[mpc(a,s),mpc(a,-s)]
    cr=sign_changes(rr,mpf(-1),mpf(11),4000)
    cc=sign_changes(rc,mpf(-1),mpf(11),4000)
    print("      %-12s %-17d %-20d %-17s %s"%(ss,cr,cc,"6 vs 4","YES" if cr!=cc else "no"),flush=True)
print()
print("   READING: a count that stays 6 vs 4 at EVERY margin is a witness with no threshold and")
print("   no second-order floor -- because it is DISCRETE, not a magnitude.")
print()
print("DONE",flush=True)
