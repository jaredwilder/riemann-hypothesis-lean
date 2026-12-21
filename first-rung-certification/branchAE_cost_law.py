"""BN102: CHARACTERIZE the size dependence -- log or power? Needs many doublings, not one.
K811: pair at the CENTER (the relevant case) and precision fixed at 400; only n varies.
PRICED (SC30): Cholesky is O(n^3) in mpmath at 400 dps. n=256 is ~17M ops -> the ceiling.
"""
from mpmath import mp, mpf, mpc, matrix, nstr, log
import random, time
mp.dps=400
def hankel(rts,m):
    p=[sum(r**k for r in rts) for k in range(0,2*m)]
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
def fail_at(M,cap):
    n=M.rows; L=matrix(cap,cap)
    for i in range(cap):
        for j in range(i+1):
            s=sum(L[i,k]*L[j,k] for k in range(j))
            if i==j:
                d=M[i,i]-s
                if d<=0: return i
                L[i,j]=mp.sqrt(d)
            else:
                L[i,j]=(M[i,j]-s)/L[j,j]
    return None
print("   FIXED: pair at center (5.0, 0.5), precision 400 digits   VARIED: n   (K811)")
print("      n       exit index    idx/log2(n)     idx/n^0.5      time")
for n in (16,32,64,128,256):
    t0=time.time()
    random.seed(4)
    base=sorted(mpf(random.uniform(0,10)) for _ in range(n-2))
    rts=list(base)+[mpc(5,mpf('0.5')),mpc(5,-mpf('0.5'))]
    cap=min(n,40)
    f=fail_at(hankel(rts,n),cap)
    if f is None:
        print("      %-7d %-13s"%(n,"none within cap"),flush=True); continue
    print("      %-7d %-13d %-15s %-14s %.1fs"%(n,f,nstr(mpf(f)/log(n,2),6),nstr(mpf(f)/mp.sqrt(n),6),time.time()-t0),flush=True)
mp.dps=30
print()
print("   READING: a CONSTANT idx/log2(n) column is logarithmic growth; a constant idx/sqrt(n)")
print("   column is a power. Neither constant means more doublings are needed.")
print()
print("DONE",flush=True)
