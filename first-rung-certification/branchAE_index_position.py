"""BN101: WHY does the exit index grow? If the growth is caused by where the pair SITS rather
than by n, the index is bounded in the variable that matters.

The pair was fixed at position 2 in a configuration spread over [0,10]. As n grows, the number of
REAL roots below position 2 grows -- and Cholesky's pivots correspond to moments, which are
dominated by the LARGEST roots. So the index may track "how many real roots lie below the pair",
not n.

TEST: hold n FIXED and move the PAIR. If the index tracks the pair's rank among the roots, the
growth is explained and the bound is in a different variable.
K811: n fixed at 64 and shown; only the pair's position varies.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import random
mp.dps=400
def hankel(rts,m):
    p=[sum(r**k for r in rts) for k in range(0,2*m)]
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
def fail_at(M):
    n=M.rows; L=matrix(n,n)
    for i in range(n):
        for j in range(i+1):
            s=sum(L[i,k]*L[j,k] for k in range(j))
            if i==j:
                d=M[i,i]-s
                if d<=0: return i
                L[i,j]=mp.sqrt(d)
            else:
                L[i,j]=(M[i,j]-s)/L[j,j]
    return None
n=64
print("   FIXED: n=64, precision 400 digits   VARIED: the pair's position only   (K811)")
print("      pair position   #real roots below   exit index")
random.seed(4)
base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
for pos in ('0.5','2.0','5.0','8.0','9.5'):
    p=mpf(pos)
    rts=list(base)+[mpc(p,mpf('0.5')),mpc(p,-mpf('0.5'))]
    below=sum(1 for r in base if r<p)
    f=fail_at(hankel(rts,n))
    print("      %-15s %-19d %s"%(pos,below,f if f is not None else "none"),flush=True)
print()
print("   and the same at n=128 to see whether the index tracks POSITION or SIZE")
random.seed(4)
base2=sorted(mpf(random.uniform(0,10)) for _ in range(126))
for pos in ('2.0','5.0','8.0'):
    p=mpf(pos)
    rts=list(base2)+[mpc(p,mpf('0.5')),mpc(p,-mpf('0.5'))]
    f=fail_at(hankel(rts,128))
    print("      n=128 pos %-6s  exit index %s"%(pos,f if f is not None else "none"),flush=True)
mp.dps=30
print()
print("DONE",flush=True)
