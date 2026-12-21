"""K610: genuinely different ATOM SHAPES, swept on the amortized instrument.

Present atoms: modulated Gaussians.  New envelopes, all giving h >= 0 (they are squares):
  E2  squared sinc-like:  h = (sin(a(r-c))/(a(r-c)) + sin(a(r+c))/(a(r+c)))^2   -- compact-ish
  E3  squared Lorentzian: h = (1/(1+((r-c)/w)^2) + 1/(1+((r+c)/w)^2))^2         -- heavy tails
  E4  squared cosine window on a finite band, zero outside

Heavy tails and hard edges are the two shapes most unlike a Gaussian, so they probe the
directions the present cone cannot reach.
"""
import math, cmath, time
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(200000)
R=250.0; N=3000; dr=2*R/N
RS=[-R+dr*i for i in range(N+1)]
UW=[]
for p in P:
    lp=math.log(p); k=1
    while p**k<=200000:
        UW.append((k*lp, lp/(p**(k/2.0)))); k+=1
A=[sum(w*math.cos(r*u) for u,w in UW) for r in RS]
def dgre(zr,zi):
    z=complex(zr,zi); s=0+0j
    while z.real<12: s-=1.0/z; z+=1
    s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
    return s.real
DG=[dgre(0.25,r/2.0) for r in RS]
def W_of(HV,poles):
    g0=sum(HV)*dr/(2*math.pi)
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return poles-g0*math.log(math.pi)+arch-q
def sinc(x): return 1.0 if abs(x)<1e-12 else math.sin(x)/x
def hs_sinc(r,a,c): return (sinc(a*(r-c))+sinc(a*(r+c)))**2
def hs_sinc_c(zr,zi,a,c):
    z=complex(zr,zi)
    def sc(w):
        return 1.0+0j if abs(w)<1e-12 else cmath.sin(w)/w
    return (sc(a*(z-c))+sc(a*(z+c)))**2
def hs_lor(r,w,c): return (1.0/(1+((r-c)/w)**2)+1.0/(1+((r+c)/w)**2))**2
def hs_lor_c(zr,zi,w,c):
    z=complex(zr,zi)
    return (1.0/(1+((z-c)/w)**2)+1.0/(1+((z+c)/w)**2))**2
CAL=5.264e-10; TH=1000*CAL
print("   new atom shapes, threshold %.3e declared in advance"%TH,flush=True)
best=None; qual=0; n=0
t0=time.time()
for c in (0.0,5.0,10.0,14.13,20.0,25.0,30.0,40.0,60.0,80.0):
    for a in (0.05,0.1,0.2,0.3,0.5,1.0):
        HV=[hs_sinc(r,a,c) for r in RS]
        pl=(hs_sinc_c(0,0.5,a,c)+hs_sinc_c(0,-0.5,a,c)).real
        w=W_of(HV,pl); n+=1
        if best is None or w<best[0]: best=(w,"sinc",a,c)
        if w<-TH: qual+=1
    for wd in (1.0,3.0,6.0,12.0,25.0,50.0):
        HV=[hs_lor(r,wd,c) for r in RS]
        pl=(hs_lor_c(0,0.5,wd,c)+hs_lor_c(0,-0.5,wd,c)).real
        w=W_of(HV,pl); n+=1
        if best is None or w<best[0]: best=(w,"lorentz",wd,c)
        if w<-TH: qual+=1
print("   swept %d new-shape settings in %.1fs"%(n,time.time()-t0),flush=True)
print("      minimum: %+.6e  (%s, param %.3f, c %.2f)"%(best[0],best[1],best[2],best[3]),flush=True)
print("      QUALIFYING witnesses: %d"%qual,flush=True)
print()
print("DONE",flush=True)
