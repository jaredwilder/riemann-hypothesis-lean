"""SA12 applied: VERIFY the direction on the first steps, then run.
Then answer the real question: what governs the criterion's firing region?
"""
from mpmath import mp, mpf, mpc, nstr
import random
mp.dps=30
def coeffs_from(rts):
    c=[mpc(1)]
    for r in rts:
        c=[c[i]-(r*c[i-1] if i>=1 else 0) for i in range(len(c))]+[-r*c[-1]]
    return [mp.re(x) for x in c[::-1]]
def newton(a):
    n=len(a)-1
    return [a[k]**2-mpf((k+1)*(n-k+1))/mpf(k*(n-k))*a[k-1]*a[k+1] for k in range(1,n)]
def drift(z):
    n=len(z)
    return [sum(2/(z[k]-z[j]) for j in range(n) if j!=k) for k in range(n)]
def step(z,h):
    k1=drift(z); z2=[z[i]+h/2*k1[i] for i in range(len(z))]
    k2=drift(z2); z3=[z[i]+h/2*k2[i] for i in range(len(z))]
    k3=drift(z3); z4=[z[i]+h*k3[i] for i in range(len(z))]
    k4=drift(z4)
    return [z[i]+h/6*(k1[i]+2*k2[i]+2*k3[i]+k4[i]) for i in range(len(z))]
random.seed(11)
base=[mpc(mpf(random.uniform(0,10)),0) for _ in range(4)]
z0=base+[mpc(5,mpf(3)),mpc(5,mpf(-3))]
print("   STEP 0 (SA12): verify the direction on 4 steps before committing")
for hs in ('0.002','-0.002'):
    z=list(z0); m0=max(abs(mp.im(x)) for x in z)
    for _ in range(4): z=step(z,mpf(hs))
    m1=max(abs(mp.im(x)) for x in z)
    print("      h=%-8s  max|Im| %s -> %s   %s"%(hs,nstr(m0,6),nstr(m1,6),"TOWARD axis" if m1<m0 else "away"),flush=True)
h=mpf('0.002')
z=list(z0)
print()
print("   the verified TOWARD-axis direction; criterion vs the pair's imaginary part")
print("      step   max |Im|         min Newton        fires?")
for s in range(0,321,20):
    mi=max(abs(mp.im(x)) for x in z)
    nv=min(newton(coeffs_from(z)))
    print("      %-6d %-16s %-17s %s"%(s,nstr(mi,8),nstr(nv,8),"YES" if nv<0 else "no"),flush=True)
    if mi<mpf('1e-12'): 
        print("      (pair has arrived on the axis)",flush=True); break
    for _ in range(20): z=step(z,h)
print()
print("DONE",flush=True)
