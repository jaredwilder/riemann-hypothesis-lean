"""K847: close the lower bound. Raise the cap to the FULL size and find the true index on the
object's own distribution. K811: distribution = zeta ordinates at every row, precision fixed.
PRICED (SC30): full Cholesky is O(n^3) at 400 dps; n=64 is 260k ops -> seconds. n=128 -> 2M, ~1 min.
"""
from mpmath import mp, mpf, mpc, matrix, zetazero, nstr
import time
mp.dps=30
G=[mp.im(zetazero(j)) for j in range(1,129)]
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
print("   FULL cap (= n). Distribution = the zeta ordinates. Precision 400. (K811)")
print("      n      exit index    increment    time")
prev=None
for n in (16,32,64):
    t0=time.time()
    g=[mpf(x) for x in G[:n-2]]
    mid=g[len(g)//2]
    rts=g+[mpc(mid,mpf('0.5')),mpc(mid,-mpf('0.5'))]
    f=fail_at(hankel(rts,n))
    inc="" if prev is None or f is None else str(f-prev)
    print("      %-6d %-13s %-12s %.1fs"%(n,f if f is not None else "NONE at full cap - criterion MISSES",inc,time.time()-t0),flush=True)
    prev=f
mp.dps=30
print()
print("   READING: an index below n is the true cost. NONE at the FULL cap means the criterion")
print("   genuinely does not fire -- the instrument would be UNSOUND as a refuter there.")
print()
print("DONE",flush=True)
