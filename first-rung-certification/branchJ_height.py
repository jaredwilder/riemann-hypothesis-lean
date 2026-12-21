"""BN202: branch J at HEIGHT -- the test that killed every previous instrument.
Keep the adversary count-preserving and fixed in displacement; push the quadruple's HEIGHT up
inside a growing on-line background. Report the RELATIVE separation of each Hankel order, and
its growth law. Gate the counts first (the law).
"""
from mpmath import mp, mpf, mpc, matrix, det, nstr
mp.dps=50
half=mpf(1)/2
def coeffs(Z,N):
    c=[mpc(1)]+[mpc(0)]*(N-1)
    for r in Z:
        a=-1/r
        nc=list(c)
        for n in range(N-1,0,-1): nc[n]=c[n]+a*c[n-1]
        c=nc
    return c
def hank(c,k):
    M=matrix(k,k)
    for i in range(k):
        for j in range(k): M[i,j]=c[i+j]
    return det(M)
print("   branch J at height. background = on-line zeros at 1..M; adversary at height T.")
print("      T      |A|=|B|   rel sep k=2        k=3            k=4            k=5")
for T in (6,12,24,48):
    M=2*T
    A=[]
    for g in range(1,M+1): A+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    drop={T,T+1}
    B=[]
    for g in range(1,M+1):
        if g in drop: continue
        B+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),mpf(T)+half)
    B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    if len(A)!=len(B):
        print("      %-6d REFUSED counts %d vs %d"%(T,len(A),len(B)),flush=True); continue
    N=14
    ca=coeffs(A,N); cb=coeffs(B,N)
    row=[]
    for k in (2,3,4,5):
        ha=mp.re(hank(ca,k)); hb=mp.re(hank(cb,k))
        row.append(nstr(abs(ha-hb)/max(abs(ha),mpf('1e-40')),6))
    print("      %-6d %-9d %-18s %-14s %-14s %s"%(T,len(A),row[0],row[1],row[2],row[3]),flush=True)
print()
print("   READING: relative separations that HOLD or GROW with T mean branch J survives the")
print("   test that killed branches H and I; ones that fall mean it dies the same way.")
print()
print("DONE",flush=True)
