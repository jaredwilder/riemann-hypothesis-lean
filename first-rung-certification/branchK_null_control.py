"""BN209: what does the gap DEPEND ON besides the height?
THE CONTROL THAT DECIDES EVERYTHING, and the campaign has never run it on this instrument:
a NULL world -- world B built by replacing two real zeros with two OTHER ON-LINE zeros at the same
count. If the gap on the null is the same size as the gap on the violation, the instrument is not
reading the displacement at all; it is reading the rearrangement.
Run both at every height, side by side. This is the falsifier the instrument has never faced.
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
print("   VIOLATION gap vs NULL gap (same rearrangement, everything stays ON the line)")
print("      T        violation |gap|      null |gap|          ratio violation/null")
for T in (30,80,150,250):
    TT=mpf(T); s=2*pi/log(TT/(2*pi))
    idx=min(range(len(G)),key=lambda i: abs(G[i]-TT))
    lo=max(0,idx-10); win=G[lo:lo+20]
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
            # NULL: four points, all ON the line, same total count, same neighbourhood
            for e in (mpf('-0.15'),mpf('0.15')):
                B+=[mpc(half,zt+e),mpc(half,-(zt+e))]
        return B
    R=lambda w: mpc((mp.re(w)-half)/s,(mp.im(w)-TT)/s)+1
    ca=coeffs([R(w) for w in A],14); ha=mp.re(hank(ca,2))
    gaps=[]
    for off in (True,False):
        B=build(off)
        if len(B)!=len(A): gaps.append(None); continue
        cb=coeffs([R(w) for w in B],14); hb=mp.re(hank(cb,2))
        gaps.append(abs(ha-hb))
    if None in gaps:
        print("      %-8d REFUSED count mismatch"%T,flush=True); continue
    v,n=gaps
    print("      %-8d %-19s %-19s %s"%(T,nstr(v,8),nstr(n,8),nstr(v/max(n,mpf('1e-40')),6)),flush=True)
print()
print("   READING: a ratio near 1 means the instrument reads REARRANGEMENT, not displacement,")
print("   and every gap reported for it so far is uninterpretable.")
print()
print("DONE",flush=True)
