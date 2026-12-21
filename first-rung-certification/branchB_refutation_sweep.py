"""K601: amortize the sweep's cost, then run it.

The prime sum recomputes g(k log p) at every setting. AMORTIZE: the prime side is
  q(t,c) = 2 sum_{p,k} lp*p^{-k/2} * g(u_pk)
and g(u) = (1/2pi) int h(r) cos(ru) dr.  Swap the order:
  q = (1/pi) int h(r) * [ sum_{p,k} lp*p^{-k/2} cos(r*u_pk) ] dr
The bracket A(r) is INDEPENDENT of the test function -- compute it ONCE on the r-grid and
every setting is then a single dot product.
"""
import math, cmath, time
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(200000)
UW=[]
for p in P:
    lp=math.log(p); k=1
    while p**k<=200000:
        UW.append((k*lp, lp/(p**(k/2.0)))); k+=1
R=250.0; N=3000; dr=2*R/N
RS=[-R+dr*i for i in range(N+1)]
t0=time.time()
A=[sum(w*math.cos(r*u) for u,w in UW) for r in RS]
print("   prime kernel A(r) precomputed once over %d prime powers, %d grid points: %.1fs"%(len(UW),len(RS),time.time()-t0),flush=True)
def digamma_re(r):
    z=complex(0.25,r/2.0); s=0+0j
    while z.real<12: s-=1.0/z; z+=1
    s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
    return s.real
DG=[digamma_re(r) for r in RS]
def hc(z,t,c): return (cmath.exp(-t*t*(z-c)**2)+cmath.exp(-t*t*(z+c)**2))**2
def W_arith(t,c):
    HV=[hc(complex(r,0),t,c).real for r in RS]
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    g0=sum(HV)*dr/(2*math.pi)
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return poles-g0*math.log(math.pi)+arch-q
GAM=[14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,
     40.918719012,43.327073281,48.005150881,49.773832478]
print("   recalibrate after amortization:")
for t,c in ((0.15,20.0),(0.2,30.0)):
    zs=2*sum(hc(complex(x,0),t,c).real for x in GAM)
    print("      t=%.2f c=%.0f  zero sum %-13.6e  W_arith %-13.6e  rel %.2e"%(t,c,zs,W_arith(t,c),abs(zs-W_arith(t,c))/abs(zs)),flush=True)
print()
# K605: declare the qualifying threshold IN ADVANCE, from the calibrated error
CAL=max(abs(2*sum(hc(complex(x,0),t,c).real for x in GAM)-W_arith(t,c)) for t,c in ((0.15,20.0),(0.2,30.0)))
THRESH=1000*CAL
print("   calibrated absolute error %.3e ; qualifying threshold declared in advance = 1000x = %.3e"%(CAL,THRESH),flush=True)
t0=time.time(); best=None; n=0; qual=[]
for ci in range(0,121,1):
    for t in (0.05,0.08,0.12,0.16,0.2,0.25,0.3,0.4,0.6,0.9):
        w=W_arith(t,float(ci)); n+=1
        if best is None or w<best[0]: best=(w,t,float(ci))
        if w < -THRESH: qual.append((w,t,float(ci)))
print("   swept %d settings in %.1fs"%(n,time.time()-t0),flush=True)
print("      minimum W_arith: %+.6e at t=%.2f c=%.1f"%(best[0],best[1],best[2]),flush=True)
print("      QUALIFYING witnesses (below -%.3e): %d"%(THRESH,len(qual)),flush=True)
for w,t,c in qual[:5]: print("         %+.6e at t=%.2f c=%.1f"%(w,t,c),flush=True)
print()
print("DONE",flush=True)
