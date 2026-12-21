"""K831 + the boundedness law: PUSH BOTH claims past their tested ranges NOW.
Claim A: the exit index saturates (tested to n=32).
Claim B: precision suffices (tested at n=32, 80 digits).
K811: one variable at a time; expected/held values shown.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import random, time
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
print("   CLAIM A pushed: exit index vs n, complex pair FIXED at (2, 0.5), precision 400 digits")
print("      n       exit index      time")
for n in (32,48,64,96,128):
    t0=time.time(); mp.dps=400
    random.seed(4)
    rts=[mpf(random.uniform(0,10)) for _ in range(n-2)]+[mpc(2,mpf('0.5')),mpc(2,-mpf('0.5'))]
    f=fail_at(hankel(rts,n))
    print("      %-7d %-15s %.1fs"%(n,f if f is not None else "NO FAILURE (unsound!)",time.time()-t0),flush=True)
print()
print("   CLAIM B pushed: minimum digits for a correct ALL-REAL verdict vs n")
print("      n       min digits ok    time")
for n in (32,48,64,96):
    t0=time.time(); best=None
    for d in (40,80,160,320,640,1280):
        mp.dps=d
        random.seed(4)
        rts=[mpf(random.uniform(0,10)) for _ in range(n)]
        if fail_at(hankel(rts,n)) is None: best=d; break
    print("      %-7d %-16s %.1fs"%(n,best,time.time()-t0),flush=True)
mp.dps=30
print()
print("DONE",flush=True)
