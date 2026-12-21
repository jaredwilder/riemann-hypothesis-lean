"""The energy run, SIZED by K478 before running.

Target argument 85 -> digits lost 21.5, terms needed 70.  Take dps = 22 + 20 = 45... but the
moments themselves need headroom, so dps = 70, K = 80.  Moments computed ONCE on a shared
high-precision grid and REUSED across deformations (K474: the grid is validated against
adaptive quadrature, which W240 already did to 50 digits).
"""
from mpmath import mp, mpf, exp, pi, quad, factorial, nstr
mp.dps=70; K=80; ZMAX=85; NP=420
def Phi(u):
    s=mpf(0)
    for n in range(1,12):
        n=mpf(n)
        s+=(2*pi**2*n**4*exp(mpf(9)*u)-3*pi*n**2*exp(mpf(5)*u))*exp(-pi*n**2*exp(4*u))
    return s
MG=900; HH=mpf(4)/MG
UG=[HH*i for i in range(MG+1)]
WG=[HH/3*(1 if i in (0,MG) else (4 if i%2==1 else 2)) for i in range(MG+1)]
PHG=[Phi(u) for u in UG]
U2=[u*u for u in UG]
def moments(t):
    wp=[WG[i]*PHG[i]*exp(t*U2[i]) for i in range(MG+1)]
    out=[]; pw=[mpf(1)]*(MG+1)
    for j in range(K):
        out.append(sum(wp[i]*pw[i] for i in range(MG+1)))
        pw=[pw[i]*U2[i] for i in range(MG+1)]
    return out
FACT=[factorial(2*j) for j in range(K)]
def Hs(mom,z):
    s=mpf(0); zp=mpf(1); z2=z*z
    for j in range(K):
        s += (-1)**j * zp/FACT[j] * mom[j]; zp*=z2
    return s
print("   SIZED energy run: dps=%d K=%d zmax=%d (rule: 21.5 digits lost, 70 terms needed)"%(mp.dps,K,ZMAX),flush=True)
print("      t       zeros   dom pair   E(6)         E(all)      inside?")
res={}
for t in (mpf('0.2'),mpf(0),mpf('-0.2')):
    mom=moments(t)
    xs=[mpf(ZMAX)*i/NP for i in range(1,NP+1)]
    vs=[Hs(mom,x) for x in xs]
    zs=[]
    for i in range(len(xs)-1):
        if vs[i]*vs[i+1]<0:
            zs.append(xs[i]+(xs[i+1]-xs[i])*vs[i]/(vs[i]-vs[i+1]))
    def E(sub):
        e=mpf(0); big=mpf(0); pr=None
        for i in range(len(sub)):
            for j in range(i+1,len(sub)):
                v=1/(sub[j]-sub[i])**2; e+=v
                if v>big: big=v; pr=(i+1,j+1)
        return e,pr
    e6,_=E(zs[:6]); ea,dp=E(zs)
    res[float(t)]=(len(zs),dp,float(e6),float(ea))
    print("      %+.2f     %3d    %-10s %-12.8f %-11.7f %s"
          %(float(t),len(zs),str(dp),float(e6),float(ea),"INSIDE" if dp and dp[1]<len(zs) else "AT EDGE"),flush=True)
print()
ts=sorted(res,reverse=True)
for idx,nm in ((2,"E(6)"),(3,"E(all)")):
    v=[res[t][idx] for t in ts]
    mono=all(v[i+1]>v[i] for i in range(len(v)-1))
    print("      %-7s %s   %s"%(nm,"  ".join("%12.8f"%x for x in v),"RISING monotone" if mono else "NOT monotone"),flush=True)
print()
print("DONE",flush=True)
