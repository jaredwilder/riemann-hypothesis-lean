"""BN203: ISOLATE THE COMMON CAUSE. Three families die at height. Two candidate causes were
confounded in every run: (C1) the BACKGROUND grows with the height, so one violation is a smaller
share of a bigger set; (C2) an INTRINSIC height effect in the instrument.
SEPARATE THEM: hold the background FIXED in size and move only the adversary's height.
If the decay persists with a fixed background, the cause is intrinsic. If it vanishes, the cause
is dilution -- and dilution is not a property of any instrument, it is a property of the OBJECT,
which would mean no instrument can ever win by this route and the campaign has been testing the
wrong thing for three branches.
Counts gated (the law). K811: only the adversary's height moves.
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
print("   BACKGROUND HELD FIXED at 20 on-line pairs (heights 1..20). only the adversary moves.")
print("      adversary T   |A|=|B|   rel sep k=2     k=3          k=4          k=5")
BG=list(range(1,21))
for T in (25,50,100,200):
    A=[]
    for g in BG: A+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    A+=[mpc(half,mpf(T)),mpc(half,-mpf(T)),mpc(half,mpf(T)+1),mpc(half,-(mpf(T)+1))]
    B=[]
    for g in BG: B+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),mpf(T)+half)
    B+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    if len(A)!=len(B):
        print("      %-13d REFUSED %d vs %d"%(T,len(A),len(B)),flush=True); continue
    N=14; ca=coeffs(A,N); cb=coeffs(B,N)
    row=[]
    for k in (2,3,4,5):
        ha=mp.re(hank(ca,k)); hb=mp.re(hank(cb,k))
        row.append(nstr(abs(ha-hb)/max(abs(ha),mpf('1e-40')),6))
    print("      %-13d %-9d %-16s %-12s %-12s %s"%(T,len(A),row[0],row[1],row[2],row[3]),flush=True)
print()
print("   READING: decay here = INTRINSIC (the instrument loses reach with height).")
print("   flat here = DILUTION was the whole cause, and dilution belongs to the object.")
print()
print("DONE",flush=True)
