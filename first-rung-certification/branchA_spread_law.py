"""BN70: re-orient. The flow REPELS forward. Can the argument run forward?

The de Bruijn-Newman setup: H_t has all real zeros for t >= Lambda, and RH is Lambda <= 0.
The flow forward in t SPREADS zeros -- measured last round. So if at ANY t_0 > 0 the zeros are
real and the flow forward keeps them real, that gives nothing about t < 0.

The real question is the BACKWARD one and it is known hard. But there is a third option the
campaign has not tested: a quantity that is MONOTONE the right way backward.

Under the Dyson drift dz_k/dt = sum 2/(z_k - z_j), what happens to
    S(t) = sum_{k<j} (z_k - z_j)^2       (spread, not energy)
Its derivative is computable exactly, and it may be monotone where the energy is not.

MEASURE: dS/dt along real configurations, and whether S decreases monotonically backward
(which would give a bound in the needed direction by the monotone-range-ceiling shape 086).
"""
from mpmath import mp, mpf, nstr
mp.dps=25
def drift(z):
    n=len(z)
    return [sum(2/(z[k]-z[j]) for j in range(n) if j!=k) for k in range(n)]
def S(z):
    n=len(z)
    return sum((z[k]-z[j])**2 for k in range(n) for j in range(k+1,n))
def Ssum_inv(z):
    n=len(z)
    return sum(1/(z[k]-z[j])**2 for k in range(n) for j in range(k+1,n))
def step(z,h):
    k1=drift(z); z2=[z[i]+h/2*k1[i] for i in range(len(z))]
    k2=drift(z2); z3=[z[i]+h/2*k2[i] for i in range(len(z))]
    k3=drift(z3); z4=[z[i]+h*k3[i] for i in range(len(z))]
    k4=drift(z4)
    return sorted(z[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(len(z)))
import random
print("   dS/dt exactly: S = sum (z_k-z_j)^2, under the repulsive drift")
print("      cfg   n    S(0)          dS/dt (numeric)   dS/dt = 2n(n-1)*? ")
for seed in range(4):
    random.seed(seed); n=6
    z=sorted(mpf(random.uniform(0,10)) for _ in range(n))
    h=mpf('1e-8')
    s0=S(z); s1=S(step(z,h))
    d=(s1-s0)/h
    print("      %-5d %-4d %-13s %-17s %s"%(seed,n,nstr(s0,8),nstr(d,10),nstr(d/(2*n*(n-1)),8)),flush=True)
print()
print("   READING: if dS/dt is a CONSTANT depending only on n, S is exactly linear in t and")
print("   the spread is an exactly known function of time -- a bound in BOTH directions.")
print()
print("   check across sizes:")
print("      n     dS/dt          dS/dt / (2n(n-1))")
for n in (3,4,5,6,8,10):
    random.seed(99); z=sorted(mpf(random.uniform(0,10)) for _ in range(n))
    h=mpf('1e-8'); d=(S(step(z,h))-S(z))/h
    print("      %-5d %-14s %s"%(n,nstr(d,10),nstr(d/(2*n*(n-1)),8)),flush=True)
print()
print("DONE",flush=True)
