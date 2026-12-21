"""K842's discharge condition: the confound removed. The base distribution is now HELD FIXED
in shape across sizes -- roots on a fixed interval with n of them, so the distribution is the
same measure at every size and only the sampling density changes.
K811: distribution shape, position and precision all fixed and shown; only n varies.
"""
from mpmath import mp, mpf, mpc, matrix, nstr
import time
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
print("   FIXED: roots UNIFORM on [0,10] (same measure at every n), precision 400   (K811)")
print("      pair at        n=16   n=32   n=64   n=128  n=256   increments")
for tag,pos in (("EDGE  0.5",mpf('0.5')),("CENTER 5.0",mpf(5))):
    row=[]
    for n in (16,32,64,128,256):
        base=[mpf(10)*(i+1)/(n-1) for i in range(n-2)]
        rts=base+[mpc(pos,mpf('0.5')),mpc(pos,-mpf('0.5'))]
        f=fail_at(hankel(rts,n),min(n,40))
        row.append(f)
    inc=[row[i+1]-row[i] if row[i+1] is not None and row[i] is not None else None for i in range(4)]
    print("      %-14s %-6s %-6s %-6s %-6s %-7s %s"%(tag,row[0],row[1],row[2],row[3],row[4],inc),flush=True)
mp.dps=30
print()
print("   READING: with the distribution held fixed, a constant increment is the log law and a")
print("   zero increment is the bounded refuter the dichotomy names.")
print()
print("DONE",flush=True)
