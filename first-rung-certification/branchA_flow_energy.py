"""BN69: does the LOCAL energy stay bounded ALONG THE FLOW?

De Bruijn-Newman heat flow on the zeros is exactly the DYSON-type ODE

    dz_k/dt = sum_{j != k} 2/(z_k - z_j)        (backward in t toward t=0 from t>0)

so the local quantity L_k = sum_{j != k} 1/(z_k - z_j)^2 is the derivative-scale of the drift.

MEASURE, not assume: evolve a finite real configuration backward under this ODE and watch
max_k L_k. If it stays bounded while gaps stay open, the hypothesis has support. If it blows up
as two zeros approach, the chain's hypothesis fails exactly where it is needed.

The CRITICAL test: start with a configuration containing an artificially CLOSE pair, and see
whether the flow pushes them apart (L bounded) or lets them collide (L blows up).

PRICED FIRST (SC30): 40 zeros, RK4, 2000 steps -> ~40*40*2000 = 3.2M ops. Seconds.
"""
from mpmath import mp, mpf, nstr
mp.dps=25
def drift(z):
    n=len(z); d=[mpf(0)]*n
    for k in range(n):
        s=mpf(0)
        for j in range(n):
            if j!=k: s+=2/(z[k]-z[j])
        d[k]=s
    return d
def L(z):
    n=len(z); out=[]
    for k in range(n):
        s=mpf(0)
        for j in range(n):
            if j!=k: s+=1/(z[k]-z[j])**2
        out.append(s)
    return out
def step(z,h):
    k1=drift(z)
    z2=[z[i]+h/2*k1[i] for i in range(len(z))]
    k2=drift(z2)
    z3=[z[i]+h/2*k2[i] for i in range(len(z))]
    k3=drift(z3)
    z4=[z[i]+h*k3[i] for i in range(len(z))]
    k4=drift(z4)
    return [z[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(len(z))]
def run(z0,h,N,tag):
    z=list(z0); mx=max(L(z)); g0=min(z[i+1]-z[i] for i in range(len(z)-1))
    for s in range(N):
        z=step(z,h)
        z.sort()
        m=max(L(z))
        if m>mx: mx=m
    g1=min(z[i+1]-z[i] for i in range(len(z)-1))
    print("      %-28s min gap %s -> %s   max L over run %s"%(tag,nstr(g0,6),nstr(g1,6),nstr(mx,8)),flush=True)
    return mx
n=20
even=[mpf(i) for i in range(n)]
close=[mpf(i) for i in range(n)]; close[10]=close[9]+mpf('0.01')
vclose=[mpf(i) for i in range(n)]; vclose[10]=vclose[9]+mpf('0.0001')
print("   FORWARD flow (h>0): the direction that spreads zeros")
for z0,tag in ((even,"even spacing"),(close,"one gap 0.01"),(vclose,"one gap 1e-4")):
    run(z0,mpf('0.001'),400,tag)
print()
print("   BACKWARD flow (h<0): the direction toward t=0, where collisions would occur")
for z0,tag in ((even,"even spacing"),(close,"one gap 0.01")):
    run(z0,mpf('-0.001'),400,tag)
print()
print("DONE",flush=True)
