"""BN105: the law on the OBJECT's OWN distribution -- the zeta ordinates themselves.
K811: the distribution is the real zeta zeros at every row; only n varies. Position held at the
middle of the ordinate range. Precision fixed at 400.
PRICED (SC30): zetazero is the cost; 128 zeros ~ a few seconds. Hankel + Cholesky at 400 dps
on n<=128 is seconds.
"""
from mpmath import mp, mpf, mpc, matrix, zetazero, nstr
import time
mp.dps=30
t0=time.time()
G=[mp.im(zetazero(j)) for j in range(1,129)]
print("   %d real zeta ordinates in %.1fs; gamma_1=%s gamma_128=%s"%(len(G),time.time()-t0,nstr(G[0],8),nstr(G[-1],8)),flush=True)
mp.dps=400
def hankel(rts,m):
    p=[sum(r**k for r in rts) for k in range(0,2*m)]
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=mp.re(p[i+j])
    return M
def fail_at(M,cap):
    L=matrix(cap,cap)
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
print()
print("   FIXED: the ZETA ordinate distribution, pair at the middle ordinate, precision 400")
print("      n      pair at        exit index   increment   time")
prev=None
for n in (16,32,64,128):
    t0=time.time()
    g=[mpf(x) for x in G[:n-2]]
    mid=g[len(g)//2]
    rts=g+[mpc(mid,mpf('0.5')),mpc(mid,-mpf('0.5'))]
    f=fail_at(hankel(rts,n),min(n,40))
    inc="" if prev is None or f is None else str(f-prev)
    print("      %-6d %-14s %-12s %-11s %.1fs"%(n,nstr(mid,7),f if f is not None else "none",inc,time.time()-t0),flush=True)
    prev=f
print()
print("   CONTROL: the same ordinates with NO complex pair must give no failure")
for n in (16,64,128):
    g=[mpf(x) for x in G[:n]]
    f=fail_at(hankel(g,n),min(n,40))
    print("      n=%-5d all real ordinates -> %s"%(n,"no failure (correct)" if f is None else "FALSE ALARM at %d"%f),flush=True)
mp.dps=30
print()
print("DONE",flush=True)
