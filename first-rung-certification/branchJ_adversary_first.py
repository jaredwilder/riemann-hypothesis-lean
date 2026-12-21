"""Branch J, adversary-first, REBUILT under the law written last round: counts printed and
checked equal BEFORE any determinant is taken. One quadruple replaces TWO on-line pairs (4 = 4).
"""
from mpmath import mp, mpf, mpc, matrix, det, nstr
mp.dps=40
half=mpf(1)/2
def coeffs_from_zeros(Z,N):
    c=[mpc(1)]+[mpc(0)]*(N-1)
    for r in Z:
        a=-1/r
        nc=list(c)
        for n in range(N-1,0,-1): nc[n]=c[n]+a*c[n-1]
        c=nc
    return c
def hankel(c,k,off=0):
    M=matrix(k,k)
    for i in range(k):
        for j in range(k): M[i,j]=c[off+i+j]
    return det(M)
A=[]
for g in range(1,9): A+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
B=[]
for g in [1,2,3,4,6,8]: B+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]   # drop 5 and 7 -> 4 points removed
z=mpc(half+mpf('0.3'),mpf(6))
B+=[z,mp.conj(z),1-z,1-mp.conj(z)]                                 # add one quadruple -> 4 points
print("   GATE 0: counts must be equal before anything is computed")
print("      |A| = %d    |B| = %d    equal? %s"%(len(A),len(B),len(A)==len(B)),flush=True)
if len(A)!=len(B):
    print("      REFUSED: adversary not count preserving. no instrument applied.",flush=True)
else:
    N=14
    ca=coeffs_from_zeros(A,N); cb=coeffs_from_zeros(B,N)
    print()
    print("      k    Hankel_k(A)                Hankel_k(B)                separates?")
    sep=0
    for k in (1,2,3,4,5):
        ha=mp.re(hankel(ca,k)); hb=mp.re(hankel(cb,k))
        rel=abs(ha-hb)/max(abs(ha),mpf('1e-30'))
        s=rel>mpf('1e-12'); sep+=1 if s else 0
        print("      %-4d %-26s %-26s %s"%(k,nstr(ha,12),nstr(hb,12),"YES" if s else "no"),flush=True)
    print()
    print("      separated at %d of 5 orders, on a COUNT-PRESERVING adversary"%sep,flush=True)
print()
print("DONE",flush=True)
