"""BN36: a reduction whose object has a POSITIVE margin.

The infimum is zero because the profile vanishes where no zeros lie. Escape: RESTRICT the
functional to test functions supported AWAY from the vanishing set -- i.e. quotient out the
directions where it is trivially zero.

Concretely: the profile W(c) is ~0 off the ordinates and ~0.4 at them. So consider the
RATIO R(c) = W(c) / D(c) where D(c) is a known nonneg reference that also vanishes off the
ordinates. If W/D has a positive infimum, the margin is restored.

Natural reference: the MAIN TERM of the zero density, log(c/2pi)/(2pi), which does NOT vanish
-- wrong shape. Instead use the profile computed with a WIDER atom, which smooths the ordinates
into a positive density. Test: is W(narrow)/W(wide) bounded below by a positive constant?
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
R=80.0; N=6000; dr=2*R/N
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
print("   restoring a margin: W at a narrow atom against W at a WIDE one (a smoothed density)")
print("      c        W(narrow t=1)    W(wide t=0.08)   ratio")
mn=None
for c in (2.0,5.0,8.0,11.0,14.13,17.0,21.02,24.0,25.01,28.0,31.0,35.0,40.0):
    wn=W_norm(1.0,c); ww=W_norm(0.08,c)
    r=wn/ww if ww!=0 else float('nan')
    if mn is None or r<mn[0]: mn=(r,c)
    print("      %-8.2f %-16.6e %-16.6e %.6f"%(c,wn,ww,r),flush=True)
print()
print("      minimum ratio %.6e at c=%.2f"%(mn[0],mn[1]),flush=True)
print("   READING: a ratio bounded below by a positive constant restores the margin the raw")
print("   profile lacks; a ratio dipping to zero or below means the quotient does not help.")
print()
print("DONE",flush=True)
