"""BN207: the denominator audit. Is the non-decay real, or a reference determinant near zero?
Print the ABSOLUTE determinants beside the relative separation, and rerun at two truncations and
two precisions. A genuine instrument keeps its ABSOLUTE gap at a stable reference magnitude and
does not move when N or dps changes.
"""
from mpmath import mp, mpf, mpc, matrix, det, log, pi, nstr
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
BG=list(range(1,21))
def run(T,N,dps):
    mp.dps=dps
    TT=mpf(T); s=2*pi/log(TT/(2*pi))
    A=[]
    for g in BG: A+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    A+=[mpc(half,TT),mpc(half,-TT),mpc(half,TT+1),mpc(half,-(TT+1))]
    B=[]
    for g in BG: B+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),TT+half); B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    R=lambda w: mpc((mp.re(w)-half)/s,(mp.im(w)-TT)/s)+1
    ca=coeffs([R(w) for w in A],N); cb=coeffs([R(w) for w in B],N)
    ha=mp.re(hank(ca,2)); hb=mp.re(hank(cb,2))
    return ha,hb
print("      T     N    dps   |ref det|             |gap|                 relative")
for T in (25,50,100,200):
    for (N,dps) in ((14,40),(18,60),(14,80)):
        ha,hb=run(T,N,dps)
        print("      %-5d %-4d %-5d %-21s %-21s %s"
              %(T,N,dps,nstr(abs(ha),8),nstr(abs(ha-hb),8),nstr(abs(ha-hb)/max(abs(ha),mpf('1e-40')),6)),flush=True)
    print(flush=True)
print("   READING: a reference magnitude that collapses toward zero means the relative measure")
print("   was inflated; readings that move with N or dps mean the instrument is numerical noise.")
print()
print("DONE",flush=True)
