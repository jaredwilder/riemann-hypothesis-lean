"""K658: the half-integer limit is INFORMATION, not an obstruction -- if it can be read.

As sigma -> 1/2+, the count tends to  R + L/2  where R = zeros strictly right, L = zeros ON
the line, both below T.  And the count at sigma < 1/2 tends to  R + L + (zeros strictly left).
By the functional equation zeros come in pairs beta, 1-beta, so zeros strictly left = R.

So with  A = limit from the right = R + L/2   and   B = count at sigma just left = 2R + L,
we get  B - 2A = 0  identically -- no information. But A alone gives R + L/2, and the TOTAL
count N = 2R + L is known exactly (the argument principle at sigma<1/2, an integer).
Therefore  R = N - 2A  and RH says R = 0, i.e.  A = N/2.

That is a CLEAN test: the right-limit must equal HALF the total count. And A is a limit of a
computable quantity, N is an exact integer. TEST it at T=16 (N=1) and T=30 (N=3).
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
mp.dps=25
DEG=8; T0=mpf(1)
def dlog(s): return mp.diff(zeta,s)/zeta(s)
def count(sigma,T,seg):
    I=mpf(0)*1j
    ys=[T0+(T-T0)*i/seg for i in range(seg+1)]
    for a,b in zip(ys,ys[1:]):
        I+= quad(lambda y: dlog(mpc(mpf(2),y))*1j, [a,b], maxdegree=DEG)
        I+= quad(lambda y: dlog(mpc(sigma,y))*1j, [b,a], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T)), [mpf(2),sigma], maxdegree=DEG)
    I+= quad(lambda x: dlog(mpc(x,T0)), [sigma,mpf(2)], maxdegree=DEG)
    return mp.re(I/(2*mp.pi*1j))
for T,seg,N in ((mpf(16),2,1),(mpf(30),4,3)):
    print("   T = %s : total count N = %d (RH predicts the right-limit A = N/2 = %s)"%(nstr(T,4),N,nstr(mpf(N)/2,4)),flush=True)
    print("      sigma            count A          A - N/2")
    for sg in (mpf('0.51'),mpf('0.501'),mpf('0.5001'),mpf('0.50001'),mpf('0.500001')):
        v=count(sg,T,seg)
        print("      %-16s %-16s %+.6e"%(nstr(sg,8),nstr(v,10),float(v-mpf(N)/2)),flush=True)
    print(flush=True)
print("   READING: A - N/2 -> 0 confirms R = 0, i.e. no zeros off the line below T. A nonzero")
print("   limit would give R = N - 2A directly, an INTEGER count of off-line zeros.")
print()
print("DONE",flush=True)
