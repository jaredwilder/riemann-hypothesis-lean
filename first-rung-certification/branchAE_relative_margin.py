"""K852: is the exit index a function of the RELATIVE MARGIN alone?
K811: vary scale and imaginary part TOGETHER so the ratio is held fixed; if the index is constant
along each ratio, the index is a function of the ratio alone.
Expected value printed beside: constant index down a column = ratio is the only variable.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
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
n=32
print("   n=32, EVEN roots on [0,S], pair at the middle, imag = r*S  (K811: ratio r held per column)")
print("      S        r=0.05   r=0.02   r=0.01   r=0.005  r=0.002")
for S in (10,40,160,640):
    row=[]
    for r in ('0.05','0.02','0.01','0.005','0.002'):
        base=[mpf(S)*i/(n-3) for i in range(n-2)]
        mid=base[len(base)//2]
        im=mpf(r)*mpf(S)
        rts=list(base)+[mpc(mid,im),mpc(mid,-im)]
        f=fail_at(hankel(rts,n))
        row.append(f if f is not None else "-")
    print("      %-8d %-8s %-8s %-8s %-8s %s"%(S,row[0],row[1],row[2],row[3],row[4]),flush=True)
mp.dps=30
print()
print("   READING: a constant COLUMN means the index depends only on the ratio -- the relative")
print("   margin -- and the scale itself is irrelevant. n-2 = 30 is the maximum.")
print()
print("DONE",flush=True)
