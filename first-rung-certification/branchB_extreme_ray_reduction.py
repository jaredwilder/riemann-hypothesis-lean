"""BN34: a sweep cannot enumerate the domain -- but an OPTIMIZER can descend in it.

W is LINEAR in h, and h ranges over a CONE.  Minimizing a linear functional over a cone gives
either 0 (at the apex) or -infinity (along a ray with negative value).  So:
   min over the cone < 0  <=>  some EXTREME RAY has W < 0.
The cone's extreme rays for the admissible set {h >= 0 even} are the POINT MASSES: h = delta_c.
W(delta_c) is therefore the decisive object, and it is a FUNCTION OF ONE VARIABLE.

W(delta_c) = poles(delta) - g0 log pi + Re psi(1/4+ic/2)/(2pi)*... -- take the limit of the
atom family as its width -> 0 at centre c, normalized.  Numerically: evaluate W on very narrow
atoms and watch the profile in c.  That profile IS the extreme-ray value, and its sign at every
c decides the whole cone.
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
def dgre(r):
    z=complex(0.25,r/2.0); s=0+0j
    while z.real<12: s-=1.0/z; z+=1
    s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
    return s.real
DG=[dgre(r) for r in RS]
def hc(z,t,c): return (cmath.exp(-t*t*(z-c)**2)+cmath.exp(-t*t*(z+c)**2))**2
def W_norm(t,c):
    HV=[hc(complex(r,0),t,c).real for r in RS]
    m=sum(HV)*dr
    if m<=0: return float('nan')
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    g0=sum(HV)*dr/(2*math.pi)
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return (poles-g0*math.log(math.pi)+arch-q)/m
print("   EXTREME-RAY profile: W normalized by the atom's mass, as the width -> 0")
print("      c        t=0.5        t=1.0        t=2.0        t=4.0      sign at t=4")
neg=[]
for c in (0.0,5.0,10.0,14.134725,18.0,21.022040,25.010858,28.0,35.0,45.0,60.0,90.0):
    row=[W_norm(t,c) for t in (0.5,1.0,2.0,4.0)]
    s="NEG" if row[-1]<0 else "pos"
    if row[-1]<0: neg.append((c,row[-1]))
    print("      %-8.3f %-12.5e %-12.5e %-12.5e %-11.5e %s"%(c,row[0],row[1],row[2],row[3],s),flush=True)
print()
print("   extreme rays with negative value: %d of 12"%len(neg),flush=True)
print("   READING: a linear functional on a cone is negative somewhere iff it is negative on an")
print("   extreme ray, so this one-variable profile decides the ENTIRE cone -- no sweep needed.")
print()
print("DONE",flush=True)
