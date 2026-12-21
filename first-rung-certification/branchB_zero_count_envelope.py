"""K533: the ZERO COUNT RULE for branch B.

Measure the residual against the zero count at FIXED height, several heights.
Report every column (K455: no extremum, all components).
"""
from mpmath import mp, mpf, log, sqrt, cos, atan2, pi, zetazero, nstr
mp.dps=30
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(20000)
def psi(x):
    t=mpf(0)
    for p in P:
        if p>x: break
        pk=p
        while pk<=x: t+=log(p); pk*=p
    return t
NZ=200
GAM=[mp.im(zetazero(k)) for k in range(1,NZ+1)]
RA=[sqrt(mpf(1)/4+g*g) for g in GAM]
PH=[atan2(g,mpf(1)/2) for g in GAM]
def side(x,N):
    lx=log(x); s=mpf(0)
    for i in range(N):
        s += 2*sqrt(x)*cos(GAM[i]*lx-PH[i])/RA[i]
    return -s - log(2*pi) - mpf(1)/2*log(1-x**-2)
print("      x        |psi-x|     resid N=25   N=50    N=100   N=200   last gamma used")
for x in (100,300,1000,3000,10000):
    x=mpf(x); lhs=psi(x)-x
    r=[abs(lhs-side(x,N)) for N in (25,50,100,200)]
    print("      %-8s %-11s %-12s %-7s %-7s %-7s %s"
          %(nstr(x,5),nstr(abs(lhs),6),nstr(r[0],5),nstr(r[1],5),nstr(r[2],5),nstr(r[3],5),nstr(GAM[199],8)),flush=True)
print()
print("   RULE CANDIDATE: the zero sum's truncation error ~ sqrt(x) * sum_{k>N} 1/gamma_k,")
print("   and gamma_k ~ 2 pi k / log k, so the tail ~ sqrt(x) log(gamma_N)/gamma_N * const.")
print("      x        sqrt(x)/gamma_N at N=200   observed resid N=200")
for x in (100,1000,10000):
    x=mpf(x)
    pred=sqrt(x)/GAM[199]
    obs=abs((psi(x)-x)-side(x,200))
    print("      %-8s %-26s %s"%(nstr(x,5),nstr(pred,8),nstr(obs,8)),flush=True)
print()
print("DONE",flush=True)
