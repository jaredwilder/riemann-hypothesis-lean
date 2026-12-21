"""BN142: actually TEST one equivalence rather than asserting its shape.

Li's criterion: RH <=> lambda_n >= 0 for all n>=1, where
    lambda_n = sum over zeros of [1 - (1 - 1/rho)^n]
and, equivalently, lambda_n is computable from the zeros. The hypothesis quantifies over all n --
INFINITE. But the campaign can MEASURE something it has never checked: how the lambda_n behave,
and whether the first failure of positivity would be detectable at a finite n.

COMPUTED TRUTH (SC33): lambda_n from the located zeros directly, no declared constants.
The sum over zeros converges slowly, so this is a TRUNCATED computation and its truncation error
must be reported, not hidden.
"""
from mpmath import mp, mpf, mpc, zetazero, nstr
import time
mp.dps=30
J=200
t0=time.time()
G=[mp.im(zetazero(j)) for j in range(1,J+1)]
print("   %d zero ordinates in %.1fs"%(J,time.time()-t0),flush=True)
def lam(n,J):
    s=mpf(0)
    for g in G[:J]:
        r=mpc(mpf(1)/2,g)
        s+= 2*mp.re(1-(1-1/r)**n)     # rho and conj(rho) together
    return s
print()
print("   lambda_n from the first J zeros; the TRUNCATION is the error term, reported")
print("      n     J=50            J=100           J=200           drift J100->J200")
for n in (1,2,3,5,10,20,40):
    a=lam(n,50); b=lam(n,100); c=lam(n,200)
    print("      %-5d %-15s %-15s %-15s %s"%(n,nstr(a,8),nstr(b,8),nstr(c,8),nstr(abs(c-b),6)),flush=True)
print()
print("   READING: positive at every n tested is CONSISTENT with the target and proves nothing;")
print("   the drift column is the honest size of what truncation hides.")
print()
print("DONE",flush=True)
