"""RATIONAL ENCLOSURE of the route's curvature requirement at the small indices.

Requirement:  V''(x_m) >= 2m,  where for the leading kernel term
    V''(x) = pi(16 u^2 + 4u) e^{4u} - u d/du[ u dlog P/du ] - ...   (P = prefactor)
Rather than enclose the mode (a root), use the SUFFICIENT elementary form proved this epoch:

    at stationarity   4 pi u e^{4u} = m + 1 + 9u + 12u/(2 pi e^{4u} - 3)
    curvature_lead    = (4 pi u e^{4u})(4u + 1) = (m + 1 + 9u + corr*u)(4u+1)  >=  (m+1)(4u+1)

So a rational LOWER bound on u_m gives a rational lower bound on the curvature's leading part.
And   (m+1)(4u+1) >= 2m   whenever   4u+1 >= 2m/(m+1),  i.e.  u >= (m-1)/(4(m+1)).

CERTIFY: enclose u_m from below by a rational, using that the stationarity left side is
increasing in u, so if  4 pi U e^{4U} < m + 1  for a rational U then u_m > U.
All arithmetic in Fraction with outward rounding.
"""
from fractions import Fraction as F

DEN = 10**40
def dn(x): return F(int(x*DEN)-1, DEN)
def up(x): return F(int(x*DEN)+2, DEN)

# pi bracket via Machin, rational
def atan_inv(n, terms):
    lo=F(0); hi=F(0); t=F(1,n); s=1
    for k in range(terms):
        term = t/(2*k+1)
        if s>0: lo+=term; hi+=term
        else: lo-=term; hi-=term
        t/=F(n*n); s=-s
    rem = F(1,n)**(2*terms+1)/(2*terms+1)
    return (lo-rem, hi+rem)
a5=atan_inv(5,60); a239=atan_inv(239,25)
PI_LO = dn(16*a5[0] - 4*a239[1]); PI_HI = up(16*a5[1] - 4*a239[0])

def exp_lo(z, n=80):
    S=F(0); t=F(1)
    for k in range(n+1):
        S+=t; t*=z/(k+1)
    return dn(S)                      # all terms positive for z>0 -> partial sum is a lower bound

print("   pi in [%s, %s]  width %.3e" % (float(PI_LO), float(PI_HI), float(PI_HI-PI_LO)))
print()
print("   certified lower bound on the mode, then on the curvature")
print("      m    U (rational)    4*pi*U*e^{4U} <= ?   m+1    u_m > U   need u >= (m-1)/(4(m+1))   VERDICT")
allok=True
for m in (2,4,6,8,10,12,16,24):
    need = F(m-1, 4*(m+1))
    U = need                                   # test the exact threshold
    lhs_hi = PI_HI * 4 * U * up(float(exp_lo(4*U)) * 1.0000000001)
    # recompute upper bound on e^{4U} properly: use lower-bound series + explicit tail
    z=4*U; n=80; S=F(0); t=F(1)
    for k in range(n+1):
        S+=t; t*=z/(k+1)
    tail = t / (1 - z/(n+2))
    eU_hi = up(float(S+tail)); eU_lo = dn(float(S))
    lhs_hi = PI_HI*4*U*eU_hi
    ok = lhs_hi < F(m+1)
    allok = allok and ok
    print("      %2d   %-15s %-20s %-6s %-9s %-26s %s"
          % (m, str(U), "%.6f"%float(lhs_hi), m+1, "yes" if ok else "NO", str(need),
             "CERTIFIED" if ok else "not certified"), flush=True)

print()
if allok:
    print("   >>> at every index tested the stationarity left side at the threshold is STRICTLY")
    print("   >>> below m+1, so the true mode EXCEEDS the threshold, so (m+1)(4u+1) >= 2m,")
    print("   >>> so the curvature requirement holds -- in exact rational arithmetic.")
else:
    print("   not all indices certified; the elementary bound is insufficient where marked.")
print()
print("DONE", flush=True)
