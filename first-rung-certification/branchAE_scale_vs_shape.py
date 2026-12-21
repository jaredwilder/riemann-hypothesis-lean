"""BN107: WHY is the index exactly n-2 on the zeta ordinates but small on artificial families?

Hypothesis worth testing (K811: one variable): the ordinates are LARGE (14..283) and UNEVENLY
spaced with a growing density. Two candidate causes, separable:
  (a) the SCALE  -- ordinates are ~10-300 while the artificial roots were 0-10
  (b) the SHAPE  -- the ordinate spacing shrinks like 2pi/log T

Test (a) by RESCALING the ordinates to [0,10] -- shape preserved, scale removed.
Test (b) by using EVENLY spaced roots on [14,283] -- scale preserved, shape removed.
Expected index printed beside each: if rescaling fixes it, the cause is scale.
"""
from mpmath import mp, mpf, mpc, matrix, zetazero, nstr
mp.dps=30
G=[mp.im(zetazero(j)) for j in range(1,33)]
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
g=[mpf(x) for x in G[:n-2]]
lo,hi=g[0],g[-1]
resc=[(x-lo)/(hi-lo)*10 for x in g]
even=[lo+(hi-lo)*i/(n-3) for i in range(n-2)]
small=[mpf(10)*i/(n-3) for i in range(n-2)]
print("   n=32, pair at the middle root, precision 400   (K811: one variable per row)")
print("      root set                          range            exit index   n-2")
for tag,base in (("ordinates (shape+scale)",g),("ordinates RESCALED to [0,10]",resc),
                 ("EVEN on [14,283] (scale only)",even),("EVEN on [0,10] (neither)",small)):
    mid=base[len(base)//2]
    rts=list(base)+[mpc(mid,mpf('0.5')),mpc(mid,-mpf('0.5'))]
    f=fail_at(hankel(rts,n))
    print("      %-33s %-16s %-12s %d"%(tag,"[%s,%s]"%(nstr(base[0],4),nstr(base[-1],4)),f if f is not None else "none",n-2),flush=True)
mp.dps=30
print()
print("   READING: the row whose index DROPS identifies the cause.")
print()
print("DONE",flush=True)
