"""K623's open: the transfer from a finite generator set to the CONTINUUM.

A continuous function nonnegative on a DENSE set is nonnegative everywhere. So if the
extreme-ray profile is CONTINUOUS in c, checking it on a dense grid to a modulus of continuity
gives nonnegativity on the whole ray family -- the continuum transfer needs only continuity
plus a Lipschitz bound.

MEASURE: the profile's variation between neighbouring grid points, which bounds its modulus of
continuity empirically, and scan a fine grid for the minimum.
"""
import math, cmath
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(100000)
UW=[]
for p in P:
    lp=math.log(p); k=1
    while p**k<=100000:
        UW.append((k*lp, lp/(p**(k/2.0)))); k+=1
R=80.0; N=8000; dr=2*R/N
RS=[-R+dr*i for i in range(N+1)]
A=[sum(w*math.cos(r*u) for u,w in UW) for r in RS]
def dgre(r):
    z=complex(0.25,r/2.0); s=0+0j
    while z.real<12: s-=1.0/z; z+=1
    s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
    return s.real
DG=[dgre(r) for r in RS]
def hc(z,t,c): return (cmath.exp(-t*t*(z-c)**2)+cmath.exp(-t*t*(z+c)**2))**2
t=0.5
def W_norm(c):
    HV=[hc(complex(r,0),t,c).real for r in RS]
    m=sum(HV)*dr
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    g0=m/(2*math.pi)
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return (poles-g0*math.log(math.pi)+arch-q)/m
CS=[0.25*i for i in range(0,161)]   # 0 to 40 in steps of 0.25
V=[W_norm(c) for c in CS]
mn=min(V); mi=V.index(mn)
lip=max(abs(V[i+1]-V[i]) for i in range(len(V)-1))/0.25
print("   dense scan of the extreme-ray profile, step 0.25, c in [0,40], %d points"%len(CS),flush=True)
print("      minimum value        %+.6e  at c = %.2f"%(mn,CS[mi]),flush=True)
print("      max |slope| between neighbours (empirical Lipschitz): %.4e"%lip,flush=True)
print("      guaranteed lower bound between grid points: min - lip*step/2 = %+.6e"%(mn-lip*0.125),flush=True)
print()
neg=[(CS[i],V[i]) for i in range(len(V)) if V[i]<0]
print("      grid points with negative value: %d"%len(neg),flush=True)
for c,v in neg[:6]: print("         c=%.2f  %+.6e"%(c,v),flush=True)
print()
print("   READING: a positive guaranteed lower bound would prove nonnegativity on the whole")
print("   interval from a finite scan; a negative one means the scan cannot conclude.")
print()
print("DONE",flush=True)
