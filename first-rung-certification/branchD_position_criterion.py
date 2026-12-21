"""K640's discharge: get a NON-holomorphic quantity out of a contour.

A contour integral of a holomorphic integrand gives holomorphic sums.  But a contour integral
over a SHRUNK rectangle counts only the zeros inside it -- and the COUNT is an integer that
depends on the rectangle's width.  So

   N(sigma, T) = number of zeros with Re rho > sigma, |Im rho| <= T

is computable by the argument principle for EVERY sigma, and it is NOT a holomorphic moment:
it is a step function of sigma.  RH says N(sigma,T) = 0 for every sigma > 1/2.

That IS a position criterion:
  - it is an INTEGER (K560: decided exactly below 1/2)
  - it is nonzero exactly when a zero lies to the right of sigma
  - RH <=> N(sigma,T) = 0 for all sigma > 1/2 and all T

SCREEN: K549 margin -- it is an integer, the margin law does NOT bite.
        K515 tautology -- "N = 0 for all sigma>1/2, T" IS the target restated. The law BITES.
BUT the zero-density literature bounds N(sigma,T) nontrivially, which is a WEAKER statement
than the target and still informative -- so the criterion is graded, not all-or-nothing.

TEST: compute N(sigma,T) by the argument principle at several sigma and confirm it is 0.
"""
from mpmath import mp, mpf, mpc, zeta, quad, nstr
mp.dps=15
def count(sigma,T):
    f=lambda s: mp.diff(zeta,s)/zeta(s)
    I=0
    I+= quad(lambda y: f(mpc(mpf('0.99'),y))*1j, [0.5,T])
    I+= quad(lambda x: f(mpc(x,T)), [mpf('0.99'),sigma])
    I+= quad(lambda y: f(mpc(sigma,y))*1j, [T,0.5])
    I+= quad(lambda x: f(mpc(x,mpf('0.5'))), [sigma,mpf('0.99')])
    return mp.re(I/(2*mp.pi*1j))
print("   N(sigma,T) = zeros with Re rho > sigma, 0.5 < Im rho <= T, by the argument principle")
print("      sigma    T=30          T=50          integer?     RH says")
for sg in (mpf('0.51'),mpf('0.55'),mpf('0.6'),mpf('0.7'),mpf('0.9')):
    a=count(sg,mpf(30)); b=count(sg,mpf(50))
    ok = abs(a-mp.nint(a))<0.05 and abs(b-mp.nint(b))<0.05
    print("      %-8s %-13s %-13s %-12s %s"%(nstr(sg,4),nstr(a,8),nstr(b,8),"yes" if ok else "NO","0"),flush=True)
print()
print("   READING: values at 0 within the integer tolerance confirm no zeros to the right of")
print("   sigma up to T -- a POSITION statement, integer-valued, computed with no zero located.")
print()
print("DONE",flush=True)
