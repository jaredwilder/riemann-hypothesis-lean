"""BN66: is the pair energy BOUNDED ABOVE on the object's zeros at all?

E = sum_{i != j} 1/(z_i - z_j)^2 over the first N zeta zero ordinates. Two things decide the
ceiling's existence, and both are measurable with no flow at all:

  1. does E converge as N grows, or diverge?
  2. if it converges, to what -- that number is a CANDIDATE ceiling at t=0.

Zeta zero spacings shrink like 2*pi/log(gamma), so the nearest-neighbour terms grow like
(log gamma)^2 -- each pair's contribution GROWS with height. The sum over all pairs at a given
zero is dominated by its neighbours. So E per zero likely DIVERGES, and E itself certainly does
if taken over infinitely many zeros.

The honest object is therefore the LOCAL energy at one zero, not the global sum.

MEASURE BOTH. Priced: zetazero is the cost; 200 zeros ~ a few seconds.
"""
from mpmath import mp, mpf, zetazero, nstr
import time
mp.dps=15
t0=time.time()
NMAX=200
g=[mp.im(zetazero(j)) for j in range(1,NMAX+1)]
print("   %d zero ordinates in %.1fs; gamma_1=%s gamma_%d=%s"%(NMAX,time.time()-t0,nstr(g[0],8),NMAX,nstr(g[-1],8)),flush=True)
print()
print("   GLOBAL energy over the first N zeros (and their conjugates are excluded here)")
print("      N      E_global          E/N")
for N in (20,50,100,150,200):
    s=mpf(0)
    for i in range(N):
        for j in range(N):
            if i!=j: s+=1/(g[i]-g[j])**2
    print("      %-6d %-17s %s"%(N,nstr(s,10),nstr(s/N,10)),flush=True)
print()
print("   LOCAL energy at one zero: L_i = sum_{j != i} 1/(g_i-g_j)^2, as the zero's height rises")
print("      i      gamma_i        L_i             L_i/(log gamma_i)^2")
for i in (5,20,50,100,150,190):
    s=mpf(0)
    for j in range(NMAX):
        if j!=i: s+=1/(g[i]-g[j])**2
    print("      %-6d %-14s %-15s %s"%(i+1,nstr(g[i],8),nstr(s,10),nstr(s/mp.log(g[i])**2,8)),flush=True)
print()
print("   READING: E_global/N roughly constant means the ENERGY PER ZERO is the bounded object;")
print("   L_i/(log gamma)^2 roughly constant means the right normalisation is by (log gamma)^2.")
print()
print("DONE",flush=True)
