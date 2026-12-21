"""BN85: distinguish TWO complex pairs from NONE -- what the parity of a product cannot do.

A product's sign counts pairs mod 2. To count them exactly, use the object that counts sign
changes rather than multiplying them: the STURM SEQUENCE / the Hermite quadratic form.

Hermite: for a real polynomial with power sums p_k, the Hankel matrix H = [p_{i+j}] has
    (number of DISTINCT real roots)  = signature of H
    (number of distinct roots)       = rank of H
so the number of complex conjugate pairs = (rank - signature)/2 -- an EXACT COUNT, not a parity.

Epoch 23 declared the Hermite route "dead on the object" for a TRUNCATION reason. That verdict
was about truncating an entire function, not about the counting power. TEST THE COUNTING POWER
directly, control first, at several pair counts INCLUDING TWO.
"""
from mpmath import mp, mpf, mpc, matrix, nstr, eig
mp.dps=40
def powersums(rts,N):
    return [sum(r**k for r in rts) for k in range(0,N)]
def hankel(p,m):
    M=matrix(m,m)
    for i in range(m):
        for j in range(m):
            M[i,j]=mp.re(p[i+j])
    return M
def sig_rank(M,tol=mpf(10)**-20):
    ev=mp.eigsy(M, eigvals_only=True)
    pos=sum(1 for e in ev if e>tol); neg=sum(1 for e in ev if e<-tol)
    return pos-neg, pos+neg
import random
random.seed(3)
print("   Hermite form: complex pairs = (rank - signature)/2   -- an EXACT COUNT")
print("      #cplx pairs   n    rank   signature   (r-s)/2   correct?")
for k in (0,1,2,3):
    n=8
    rts=[mpf(random.uniform(0,10)) for _ in range(n-2*k)]
    for m in range(k):
        rts=rts+[mpc(mpf(2+3*m),mpf('0.8')),mpc(mpf(2+3*m),-mpf('0.8'))]
    p=powersums(rts,2*n)
    M=hankel(p,n)
    s,r=sig_rank(M)
    got=(r-s)//2
    print("      %-13d %-4d %-6d %-11d %-9d %s"%(k,n,r,s,got,"YES" if got==k else "NO (%d)"%got),flush=True)
print()
print("   and at SMALL imaginary part -- the margin the other detectors lost")
for d in ('0.5','0.1','0.01','0.001'):
    n=8; k=2
    random.seed(3)
    rts=[mpf(random.uniform(0,10)) for _ in range(n-2*k)]
    for m in range(k):
        rts=rts+[mpc(mpf(2+3*m),mpf(d)),mpc(mpf(2+3*m),-mpf(d))]
    p=powersums(rts,2*n); M=hankel(p,n); s,r=sig_rank(M)
    got=(r-s)//2
    print("      imag %-9s rank %-4d signature %-5d count %-4d %s"%(d,r,s,got,"correct" if got==2 else "WRONG"),flush=True)
print()
print("DONE",flush=True)
