"""BN162: the seal gives a computable height where any budget is exceeded. COMPUTE IT for the
campaign's measured constant, and ask what the number actually means.
Measured: rough ~ 1.0 * log(gamma). A budget B is exceeded at gamma > exp(B/1.0) = e^B.
"""
from mpmath import mp, mpf, nstr, exp, log
mp.dps=20
c=mpf(1)          # measured constant, roughness / log(gamma) -> 1.0
print("   height at which the measured law exceeds a budget, c = %s"%nstr(c,4))
print("      budget B (samples/side)   height gamma = exp(B/c)      zeros below it ~ (g/2pi)log(g/2pi e)")
for B in (10,25,50,100,200,700):
    g=exp(mpf(B)/c)
    try:
        N=(g/(2*mp.pi))*log(g/(2*mp.pi*mp.e))
    except Exception:
        N=mpf('inf')
    print("      %-25d %-28s %s"%(B,nstr(g,8),nstr(N,8)),flush=True)
print()
print("   READING: the budget is in SAMPLES PER SIDE. The campaign's measured runs used 25-100.")
print("   The height at which 100 is exceeded, and how many zeros lie below it, is the honest")
print("   statement of how far this instrument reaches at a fixed cost.")
print()
print("DONE",flush=True)
