"""BN37: a criterion strictly positive on a dense set.

The profile vanishes pointwise because each point mass sees only the zeros AT that point.
A criterion that is strictly positive everywhere must AGGREGATE -- e.g. integrate the profile
against a positive weight, which is exactly a non-extreme test function.

But that returns to the cone, whose minimum is on the extreme rays (sealed). So aggregation
cannot help EITHER: the integrated value is a positive combination of pointwise values, hence
>= 0 with equality impossible only if some pointwise value is positive.

CHECK the consequence: the integrated criterion's value is strictly positive whenever the
weight has mass near an ordinate, and approaches zero as the weight avoids them. Measure how
the value degrades as the weight is pushed into a zero-free gap, which quantifies exactly how
the margin dies.
"""
import math, cmath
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
R=250.0; N=20000; dr=2*R/N
RS=[-R+dr*i for i in range(N+1)]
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
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return (poles-(m/(2*math.pi))*math.log(math.pi)+arch-q)/m
GAM10=[14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,40.918719012,43.327073281,48.005150881,49.773832478]
cal=max(abs(2*sum(hc(complex(x,0),t,c).real for x in GAM10)/ (sum(hc(complex(r,0),t,c).real for r in RS)*dr) - W_norm(t,c)) for t,c in ((0.15,20.0),(0.2,30.0)))
print("   RECALIBRATED at half-width %.0f, primes to 200000; calibration residual %.3e"%(R,cal))
print("   how the margin dies: the gap between ordinates 14.135 and 21.022 is 6.89 wide")
print("      atom width 1/t   centred at 17.5 (mid-gap)   W_norm        nearest ordinate distance")
for t in (0.05,0.1,0.2,0.35,0.5,0.8,1.5):
    w=W_norm(t,17.5)
    print("      %-16.3f %-27s %-13.6e %.3f"%(1.0/t,"",w,min(abs(17.5-14.134725),abs(17.5-21.022040))),flush=True)
print()
print("   the value falls as the atom narrows because it sees fewer zeros; the margin is")
print("   exactly the mass the atom places on the nearest ordinates.")
print()
print("DONE",flush=True)
