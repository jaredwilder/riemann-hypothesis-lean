"""K1098's discharge: rescale BOTH coordinates consistently.
Local spacing at height t is s(t) = 2 pi / log(t/2pi). A consistent local rescaling sends
  height   -> (height - T) / s(T)      [centred on the adversary, unit mean spacing]
  real part-> (real part - 1/2) / s(T) [SAME divisor, so the map is a similarity, not a shear]
This is the only rescaling that does not distort angles, and the previous construction failed
precisely by shearing. Adversary first, counts gated, background fixed.
"""
from mpmath import mp, mpf, mpc, matrix, det, log, pi, nstr
mp.dps=40
half=mpf(1)/2
def coeffs(Z,N):
    c=[mpc(1)]+[mpc(0)]*(N-1)
    for r in Z:
        if abs(r)<mpf('1e-30'): return None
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
BG=list(range(1,21))
print("   SIMILARITY rescaling (same divisor on both coordinates), centred on the adversary")
print("      T        |A|=|B|   rel sep k=2      k=3           k=4           k=5")
for T in (25,50,100,200):
    TT=mpf(T); s=2*pi/log(TT/(2*pi))
    A=[]
    for g in BG: A+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    A+=[mpc(half,TT),mpc(half,-TT),mpc(half,TT+1),mpc(half,-(TT+1))]
    B=[]
    for g in BG: B+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),TT+half)
    B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    if len(A)!=len(B):
        print("      %-8d REFUSED %d vs %d"%(T,len(A),len(B)),flush=True); continue
    def R(z): return mpc((mp.re(z)-half)/s, (mp.im(z)-TT)/s) + 1   # +1 keeps it away from 0
    AU=[R(z) for z in A]; BU=[R(z) for z in B]
    N=14; ca=coeffs(AU,N); cb=coeffs(BU,N)
    if ca is None or cb is None:
        print("      %-8d REFUSED zero at the origin"%T,flush=True); continue
    row=[]
    for k in (2,3,4,5):
        ha=mp.re(hank(ca,k)); hb=mp.re(hank(cb,k))
        row.append(nstr(abs(ha-hb)/max(abs(ha),mpf('1e-40')),6))
    print("      %-8d %-9d %-17s %-13s %-13s %s"%(T,len(A),row[0],row[1],row[2],row[3]),flush=True)
print()
print("   compare: RAW 2.60e-5 1.66e-6 1.05e-7 6.61e-9 | HEIGHT-ONLY 4.70e-3 7.30e-6 7.42e-8 1.48e-9")
print()
print("DONE",flush=True)
