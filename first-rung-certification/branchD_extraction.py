"""K668: is the instrument actually inaccurate INSIDE the linear regime, or was that assumed?

The earlier readings at 0.501 through 0.5000001 gave E/d constant to SEVEN digits. That is not
the behaviour of an inaccurate instrument -- it is a clean signal. So the claim that the
instrument cannot compute inside the linear regime may itself be wrong.

TEST it directly: inside the linear regime, run a CONTROL. At height 16 with N=1 known exactly,
the predicted value is A(d) = 1/2 + c*d with c measured. Check the instrument reproduces a
KNOWN quantity there -- namely, extrapolate from two abscissae INSIDE the regime and see whether
R = N - 2*A_ext comes out 0.
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
mp.dps=30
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
print("   Richardson INSIDE the linear regime, height 16, N = 1, RH says R = 0")
print("      d          A(1/2+d)          A(1/2+d/2)        A_ext            R = 1 - 2A_ext")
for d in (mpf('1e-3'),mpf('1e-4'),mpf('1e-5'),mpf('1e-6')):
    a1=count(mpf(1)/2+d,mpf(16),2)
    a2=count(mpf(1)/2+d/2,mpf(16),2)
    ae=2*a2-a1
    R=1-2*ae
    print("      %-10s %-17s %-17s %-16s %s"%(nstr(d,4),nstr(a1,10),nstr(a2,10),nstr(ae,10),nstr(R,8)),flush=True)
print()
print("   READING: R -> 0 means the extraction works INSIDE the regime and the instrument is")
print("   accurate there after all; the failure was extrapolating from OUTSIDE it.")
print()
print("DONE",flush=True)
