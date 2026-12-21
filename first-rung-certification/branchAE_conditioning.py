"""K827: separate ILL-CONDITIONING from a WRONG CRITERION in one measurement.
Rerun the failing control (n=32, all real) at rising precision. If the false alarm disappears,
it was conditioning; if it persists at any precision, the criterion is wrong.
K811: precision is the ONLY variable; the configuration is identical at every row and shown.
"""
from mpmath import mp, mpf, matrix, nstr
import random
def hankel(rts,m):
    p=[sum(r**k for r in rts) for k in range(0,2*m)]
    M=matrix(m,m)
    for i in range(m):
        for j in range(m): M[i,j]=p[i+j]
    return M
def chol_fail_at(M):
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
print("   IDENTICAL configuration at every row: seed 4, n=32, ALL REAL (K811: shown fixed)")
print("   VARIED: working precision only")
print("      digits   first bad pivot     verdict")
for d in (40,80,160,320,640):
    mp.dps=d
    random.seed(4)
    rts=[mpf(random.uniform(0,10)) for _ in range(32)]
    f=chol_fail_at(hankel(rts,32))
    print("      %-8d %-19s %s"%(d,f if f is not None else "none","FALSE ALARM" if f is not None else "correct"),flush=True)
mp.dps=30
print()
print("   READING: a false alarm that VANISHES with precision was conditioning; one that")
print("   PERSISTS at 640 digits is a wrong criterion.")
print()
print("DONE",flush=True)
