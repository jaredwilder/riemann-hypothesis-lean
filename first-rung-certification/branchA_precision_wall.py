"""K783's live caveat: the count is read from eigenvalue SIGNS against a tolerance.

Epoch 23 measured the minimum Hermite MINOR passing smoothly through zero at the crossing
(0.0095 / 9.95e-5 / 9.995e-7 / 0 / -0.004) while the root count jumped. If the SIGNATURE has the
same behaviour, the exact count is an illusion at the margin.

Test the whole approach to the boundary: drive a pair to imag -> 0 and read BOTH the signature
count AND the smallest |eigenvalue|. If the smallest eigenvalue collapses toward the tolerance
while the count stays right, the count is right only while the arithmetic outruns the margin --
which is a precision statement, not a discrete one.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import random
mp.dps=60
def powersums(rts,N):
    return [sum(r**k for r in rts) for k in range(0,N)]
def hankel(p,m):
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
print("   approach to the boundary: signature count vs the smallest |eigenvalue|")
print("      imag        count   min |eig|            ratio to imag^2")
random.seed(3); n=8; k=1
for e in (1,2,3,4,5,6,8):
    d=mpf(10)**(-e)
    random.seed(3)
    rts=[mpf(random.uniform(0,10)) for _ in range(n-2*k)]
    rts+=[mpc(mpf(2),d),mpc(mpf(2),-d)]
    M=hankel(powersums(rts,2*n),n)
    ev=mp.eigsy(M,eigvals_only=True)
    tol=mpf(10)**-40
    pos=sum(1 for x in ev if x>tol); neg=sum(1 for x in ev if x<-tol)
    cnt=(pos+neg-(pos-neg))//2
    mn=min(abs(x) for x in ev)
    print("      %-11s %-7d %-20s %s"%(nstr(d,4),cnt,nstr(mn,10),nstr(mn/d**2,10)),flush=True)
print()
print("   READING: if min|eig| falls like imag^2 the margin is RESOLVABLE only while")
print("   precision exceeds imag^2 -- the same precision wall, now quantified exactly.")
print()
print("DONE",flush=True)
