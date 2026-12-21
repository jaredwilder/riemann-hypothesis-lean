"""BN208: RUN IT ON THE OBJECT. Replace the synthetic on-line background with the ACTUAL zeta
zeros, and ask the instrument the only question it can answer honestly:
  world A = the real zeros near height T (all on the line);
  world B = the same set with one pair replaced by a count-preserving off-line quadruple.
If the absolute gap stays stable on the REAL background too, the instrument's height stability is
a property of the object and not of the synthetic ladder. Counts gated. Two heights per setting.
"""
from mpmath import mp, mpf, mpc, matrix, det, log, pi, zetazero, nstr
mp.dps=40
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
print("   REAL zeta zeros as the background. window of 20 zeros centred near T.")
print("      T        #zeros   |ref det|          |gap|              relative")
G=[mp.im(zetazero(j)) for j in range(1,321)]
for T in (30,80,150,250):
    TT=mpf(T); s=2*pi/log(TT/(2*pi))
    idx=min(range(len(G)),key=lambda i: abs(G[i]-TT))
    lo=max(0,idx-10); win=G[lo:lo+20]
    if len(win)<20: continue
    A=[]
    for g in win: A+=[mpc(half,g),mpc(half,-g)]
    # B: drop two real zeros, add one quadruple at their mean height, displaced
    drop=win[9],win[10]
    B=[]
    for g in win:
        if g in drop: continue
        B+=[mpc(half,g),mpc(half,-g)]
    zt=(drop[0]+drop[1])/2
    z=mpc(half+mpf('0.3'),zt)
    B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    if len(A)!=len(B):
        print("      %-8d REFUSED %d vs %d"%(T,len(A),len(B)),flush=True); continue
    R=lambda w: mpc((mp.re(w)-half)/s,(mp.im(w)-TT)/s)+1
    ca=coeffs([R(w) for w in A],14); cb=coeffs([R(w) for w in B],14)
    ha=mp.re(hank(ca,2)); hb=mp.re(hank(cb,2))
    print("      %-8d %-8d %-18s %-18s %s"%(T,len(A),nstr(abs(ha),8),nstr(abs(ha-hb),8),
          nstr(abs(ha-hb)/max(abs(ha),mpf('1e-40')),6)),flush=True)
print()
print("   compare synthetic: |gap| 0.28755 0.28834 0.33577 0.34364 across T=25..200")
print()
print("DONE",flush=True)
