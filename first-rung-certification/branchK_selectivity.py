"""BN210: is the trade-off an accident or a consequence of what the campaign already sealed?
PREDICTION from receipt 168 (a common divisor preserves ratios): a similarity rescales the
violation gap and the null gap by the SAME factor, so the SELECTIVITY RATIO violation/null must be
INVARIANT under it. If so, rescaling can never buy selectivity -- and the epoch's own seal explains
the epoch's own failure.
TEST: compute violation/null in BOTH coordinates, raw and similarity-rescaled, same worlds.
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
G=[mp.im(zetazero(j)) for j in range(1,321)]
print("      T       raw  viol/null        rescaled viol/null     equal?")
for T in (30,80,150,250):
    TT=mpf(T); s=2*pi/log(TT/(2*pi))
    idx=min(range(len(G)),key=lambda i: abs(G[i]-TT))
    win=G[max(0,idx-10):max(0,idx-10)+20]
    if len(win)<20: continue
    A=[]
    for g in win: A+=[mpc(half,g),mpc(half,-g)]
    drop=(win[9],win[10]); zt=(drop[0]+drop[1])/2
    def build(off):
        B=[]
        for g in win:
            if g in drop: continue
            B+=[mpc(half,g),mpc(half,-g)]
        if off:
            z=mpc(half+mpf('0.3'),zt); B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
        else:
            for e in (mpf('-0.15'),mpf('0.15')): B+=[mpc(half,zt+e),mpc(half,-(zt+e))]
        return B
    out=[]
    for R in (lambda w: w, lambda w: mpc((mp.re(w)-half)/s,(mp.im(w)-TT)/s)+1):
        ca=coeffs([R(w) for w in A],14); ha=mp.re(hank(ca,2))
        gs=[]
        for off in (True,False):
            B=build(off); cb=coeffs([R(w) for w in B],14); gs.append(abs(ha-mp.re(hank(cb,2))))
        out.append(gs[0]/max(gs[1],mpf('1e-40')))
    eq = abs(out[0]-out[1])/max(out[0],mpf('1e-40')) < mpf('0.02')
    print("      %-7d %-18s %-22s %s"%(T,nstr(out[0],8),nstr(out[1],8),"YES" if eq else "no"),flush=True)
print()
print("   READING: equality means selectivity is INVARIANT under rescaling, so no similarity can")
print("   ever buy it, and the epoch's trade-off follows from a theorem it already sealed.")
print()
print("DONE",flush=True)
