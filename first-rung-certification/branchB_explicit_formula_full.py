"""K596: the POLE TERMS, computed from the test function at complex argument.

The explicit formula for xi carries, besides the zero sum, contributions from the pole of zeta
at s=1 (and the trivial structure).  In the Weil form with h even and its transform g:
   sum_rho h(gamma_rho)  =  h(i/2) + h(-i/2)  -  g(0) log pi  +  (1/2pi) int h(r) Re psi(1/4+ir/2) dr
                            -  2 sum_{p,k} (log p) p^{-k/2} g(k log p)

So the ZERO side equals pole terms + archimedean - prime sum.  The campaign omitted BOTH the
pole terms h(+/- i/2) and the -g(0) log pi term.

h(r) = (exp(-t^2(r-c)^2) + exp(-t^2(r+c)^2))^2 is entire, so h(i/2) is computable directly.
Compute all four pieces and check the identity.
"""
import math, cmath
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(200000)
GAM=[14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,
     40.918719012,43.327073281,48.005150881,49.773832478,52.970321478,56.446247697,
     59.347044003,60.831778525,65.112544048,67.079810529,69.546401711,72.067157674,
     75.704690699,77.144840069,79.337375020,82.910380854,84.735492981,87.425274613,
     88.809111208,92.491899271,94.651344041,95.870634228,98.831194218,101.317851006]
GMAX=GAM[-1]
def hc(z,t,c): return (cmath.exp(-t*t*(z-c)**2)+cmath.exp(-t*t*(z+c)**2))**2
def h(r,t,c): return hc(complex(r,0),t,c).real
R=300.0; N=6000; dr=2*R/N
RS=[-R+dr*i for i in range(N+1)]
def digamma_re(r):
    # Re psi(1/4 + i r/2) via mpmath-free asymptotic with correction
    z=complex(0.25,r/2.0)
    s=0+0j
    while z.real<12:
        s-=1.0/z; z+=1
    s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
    return s.real
print("   all four pieces of the explicit formula, with poles and the log-pi term included")
print("      t     c      zero_sum     poles       -g0*logpi    arch        prime       identity residual")
for t,c in ((0.15,20.0),(0.2,30.0),(0.12,10.0)):
    HV=[h(r,t,c) for r in RS]
    zs=2*sum(h(x,t,c) for x in GAM)
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    g0=sum(HV)*dr/(2*math.pi)
    logpi=-g0*math.log(math.pi)
    arch=sum(HV[i]*digamma_re(RS[i]) for i in range(len(RS)))*dr/(2*math.pi)
    def gnum(u):
        s=0.0
        for i,r in enumerate(RS): s+=HV[i]*math.cos(r*u)
        return s*dr/(2*math.pi)
    q=0.0
    for p in P:
        lp=math.log(p); k=1
        while p**k<=200000:
            q += lp/(p**(k/2.0))*gnum(k*lp); k+=1
    q*=2
    rhs=poles+logpi+arch-q
    print("      %-5.2f %-6.1f %-12.5e %-11.5e %-12.5e %-11.5e %-11.5e %+.5e"
          %(t,c,zs,poles,logpi,arch,q,zs-rhs),flush=True)
print()
print("   READING: a small identity residual means all pieces are correct; a large one names")
print("   which piece is still wrong by its own magnitude.")
print()
print("DONE",flush=True)
