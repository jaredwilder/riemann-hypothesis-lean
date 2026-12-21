"""BN87: an instrument whose cost does NOT grow as the margin shrinks.

Every instrument so far measured the configuration and paid for resolution. The cost grew because
the QUESTION was "is this pair off the line", whose answer needs resolution at the pair's scale.

The escape is a question whose answer is INSENSITIVE to the margin. The Hermite form gives one:
the SIGNATURE is a count of positive eigenvalues, and a count is stable under any perturbation
smaller than the spectral gap. So the cost is set by the gap -- which we measured falling like
eps^2 -- UNLESS the form is normalised so the gap does not shrink.

TEST: does normalising the Hermite matrix (by its own scale, or by using the moments of a
NORMALISED measure) keep the smallest eigenvalue away from zero as the pair approaches?
If the normalised gap is constant, the cost stops growing and BN87 is answered.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import random
mp.dps=60
def powersums(rts,N): return [sum(r**k for r in rts) for k in range(0,N)]
def hankel(p,m):
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
def gaps(M):
    ev=mp.eigsy(M,eigvals_only=True)
    return min(abs(x) for x in ev), max(abs(x) for x in ev)
random.seed(3); n=8; k=1
print("   raw gap vs three normalisations, as the pair approaches the axis")
print("      imag       raw min|eig|        min/max (relative)     min/trace           min/det^(1/n)")
for e in (1,2,3,4,6):
    d=mpf(10)**(-e)
    random.seed(3)
    rts=[mpf(random.uniform(0,10)) for _ in range(n-2*k)]
    rts+=[mpc(mpf(2),d),mpc(mpf(2),-d)]
    M=hankel(powersums(rts,2*n),n)
    mn,mx=gaps(M)
    tr=sum(M[i,i] for i in range(n))
    ev=mp.eigsy(M,eigvals_only=True)
    pr=mpf(1)
    for x in ev: pr*=abs(x)
    dn=pr**(mpf(1)/n)
    print("      %-10s %-19s %-21s %-19s %s"%(nstr(d,4),nstr(mn,8),nstr(mn/mx,8),nstr(mn/tr,8),nstr(mn/dn,8)),flush=True)
print()
print("   READING: a normalisation whose ratio stays CONSTANT as imag falls is one whose cost")
print("   does not grow. A ratio still falling like imag^2 is the same wall in new clothes.")
print()
print("DONE",flush=True)
