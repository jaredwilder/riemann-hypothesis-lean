"""BN205: BUILD the unfolded instrument, and test it against the constructed adversary FIRST
(the epoch-29 law), with the counts gated (the round-32 law).
The instrument: read the zeros in the unfolded variable u = theta(t)/pi, where the mean spacing
is 1 at every height, then apply the SAME Hankel-determinant reader branch J used. If the raw
coordinate was the whole problem, the relative separation should now HOLD with height instead of
falling like t^-4.
"""
from mpmath import mp, mpf, mpc, matrix, det, siegeltheta, pi, nstr
mp.dps=40
half=mpf(1)/2
def unf(t): return siegeltheta(mp.fabs(t))/pi * (1 if t>=0 else -1)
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
def toU(z):
    """map a zero to the unfolded plane: height -> theta/pi, displacement kept as the real part"""
    return mpc(mp.re(z), unf(mp.im(z)))
BG=list(range(1,21))
print("   unfolded instrument, background FIXED (20 pairs), only the adversary's height moves")
print("      T        |A|=|B|   rel sep k=2      k=3           k=4           k=5")
for T in (25,50,100,200):
    A=[]
    for g in BG: A+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    A+=[mpc(half,mpf(T)),mpc(half,-mpf(T)),mpc(half,mpf(T)+1),mpc(half,-(mpf(T)+1))]
    B=[]
    for g in BG: B+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),mpf(T)+half)
    B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    if len(A)!=len(B):
        print("      %-8d REFUSED %d vs %d"%(T,len(A),len(B)),flush=True); continue
    AU=[toU(z) for z in A]; BU=[toU(z) for z in B]
    N=14; ca=coeffs(AU,N); cb=coeffs(BU,N)
    row=[]
    for k in (2,3,4,5):
        ha=mp.re(hank(ca,k)); hb=mp.re(hank(cb,k))
        row.append(nstr(abs(ha-hb)/max(abs(ha),mpf('1e-40')),6))
    print("      %-8d %-9d %-17s %-13s %-13s %s"%(T,len(A),row[0],row[1],row[2],row[3]),flush=True)
print()
print("   compare branch J RAW at the same heights: 2.60e-5, 1.66e-6, 1.05e-7, 6.61e-9 (k=2)")
print()
print("DONE",flush=True)
