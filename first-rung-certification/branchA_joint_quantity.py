"""BN72: a quantity that is BOTH collision-sensitive and exactly controlled.

The spread S = sum (z_k-z_j)^2 has dS/dt = 2n^2(n-1), exactly constant. That happened because
the drift is a gradient flow. The SAME calculation applies to any symmetric function -- so
compute dF/dt exactly for the collision-sensitive candidates and look for another exact law:

  F1 = sum log|z_k - z_j|      (the log-gas energy; -> -inf at collision: COLLISION-SENSITIVE)
  F2 = sum |z_k - z_j|         (collision-sensitive only weakly)
  F3 = sum 1/(z_k-z_j)^2       (the energy; -> +inf at collision)

F1 is the key candidate: it is the flow's own potential, blows to -infinity at any collision, and
its derivative under a gradient flow is the squared norm of the drift -- possibly exactly known.

MEASURE dF/dt for each, across configurations and sizes, looking for configuration-independence.
"""
from mpmath import mp, mpf, nstr, log
import random
mp.dps=25
def drift(z):
    n=len(z)
    return [sum(2/(z[k]-z[j]) for j in range(n) if j!=k) for k in range(n)]
def F1(z):
    n=len(z); return sum(log(abs(z[k]-z[j])) for k in range(n) for j in range(k+1,n))
def F2(z):
    n=len(z); return sum(abs(z[k]-z[j]) for k in range(n) for j in range(k+1,n))
def F3(z):
    n=len(z); return sum(1/(z[k]-z[j])**2 for k in range(n) for j in range(k+1,n))
def step(z,h):
    k1=drift(z); z2=[z[i]+h/2*k1[i] for i in range(len(z))]
    k2=drift(z2); z3=[z[i]+h/2*k2[i] for i in range(len(z))]
    k3=drift(z3); z4=[z[i]+h*k3[i] for i in range(len(z))]
    k4=drift(z4)
    return sorted(z[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(len(z)))
def nrm2(z):
    return sum(d**2 for d in drift(z))
h=mpf('1e-9')
print("   exact rates for three candidates; looking for configuration-INDEPENDENCE")
print("      cfg  n   dF1/dt        |drift|^2     dF1/dt ratio   dF2/dt        dF3/dt")
for seed in range(5):
    random.seed(seed); n=6
    z=sorted(mpf(random.uniform(0,10)) for _ in range(n))
    zn=step(z,h)
    d1=(F1(zn)-F1(z))/h; d2=(F2(zn)-F2(z))/h; d3=(F3(zn)-F3(z))/h; q=nrm2(z)
    print("      %-4d %-3d %-13s %-13s %-14s %-13s %s"%(seed,n,nstr(d1,8),nstr(q,8),nstr(d1/q,8),nstr(d2,8),nstr(d3,8)),flush=True)
print()
print("   READING: dF1/dt = |drift|^2 / 2 exactly would make the log-gas energy MONOTONE")
print("   increasing forward at a rate we can bound -- collision-sensitive AND controlled.")
print()
print("DONE",flush=True)
