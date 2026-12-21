"""BN98: DECIDE the property without producing a count.

Counting costs ~n because it resolves n objects. A decision procedure need not: it needs one bit.

The classical no-count decider for "all roots real" is a POSITIVITY test, not a count:
    H has all real roots  <=>  the Hermite form H is POSITIVE SEMIDEFINITE.
Positive semidefiniteness is decided by CHOLESKY, which fails on the first negative pivot -- it
does NOT compute the spectrum, does not count anything, and can EXIT EARLY.

So the cost of a NO answer is the position of the first bad pivot, not n. The cost of a YES answer
is still n pivots -- but a YES is the property holding, and the campaign wants to REFUTE.

MEASURE: where does Cholesky fail, as a function of where the complex pair sits? If the failure
position is independent of n, the refutation cost is bounded while the count's is linear.
K811: n varied, everything else fixed and shown.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import random, time
mp.dps=40
def hankel(rts,m):
    p=[sum(r**k for r in rts) for k in range(0,2*m)]
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
def chol_fail_at(M):
    n=M.rows
    L=matrix(n,n)
    for i in range(n):
        for j in range(i+1):
            s=sum(L[i,k]*L[j,k] for k in range(j))
            if i==j:
                d=M[i,i]-s
                if d<=0: return i          # FIRST bad pivot
                L[i,j]=mp.sqrt(d)
            else:
                L[i,j]=(M[i,j]-s)/L[j,j]
    return None
print("   FIXED: one complex pair at imag 0.5, position 2   VARIED: n only   (K811)")
print("      n      pivots until failure     n (a count would need)   time")
for n in (6,10,16,24,32):
    t0=time.time()
    random.seed(4)
    rts=[mpf(random.uniform(0,10)) for _ in range(n-2)]+[mpc(2,mpf('0.5')),mpc(2,-mpf('0.5'))]
    M=hankel(rts,n)
    f=chol_fail_at(M)
    print("      %-6d %-24s %-24d %.1fs"%(n,f if f is not None else "no failure (PSD)",n,time.time()-t0),flush=True)
print()
print("   CONTROL: all-real configurations must show NO failure")
for n in (6,16,32):
    random.seed(4)
    rts=[mpf(random.uniform(0,10)) for _ in range(n)]
    f=chol_fail_at(hankel(rts,n))
    print("      n=%-5d all real -> %s"%(n,"no failure (correct)" if f is None else "FALSE ALARM at %d"%f),flush=True)
print()
print("DONE",flush=True)
