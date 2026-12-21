"""BN34: the family is two-parameter; the criterion quantifies over ALL admissible h.
Widen the family in the one direction that is cheap after amortization: h is a POSITIVE
combination of the modulated atoms, so sweep COMBINATIONS, not just single atoms.

W is LINEAR in h, so W(sum a_i h_i) = sum a_i W(h_i) with a_i >= 0.  Therefore:
   min over nonneg combinations = min over single atoms (times the coefficient).
A negative combination exists IFF a negative atom exists.

That is a THEOREM about the family, not a computation: linearity collapses the combination
search to the atom search already done.  Verify linearity numerically, then state the
consequence -- the sweep already covered every nonnegative combination of its atoms.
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
def dg(r):
    z=complex(0.25,r/2.0); s=0+0j
    while z.real<12: s-=1.0/z; z+=1
    s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
    return s.real
DG=[dg(r) for r in RS]
def hc(z,t,c): return (cmath.exp(-t*t*(z-c)**2)+cmath.exp(-t*t*(z+c)**2))**2
def W_of_HV(HV,poles):
    g0=sum(HV)*dr/(2*math.pi)
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return poles-g0*math.log(math.pi)+arch-q
def W_atom(t,c):
    HV=[hc(complex(r,0),t,c).real for r in RS]
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    return W_of_HV(HV,poles)
print("   LINEARITY check: W(a*h1 + b*h2) == a*W(h1) + b*W(h2) ?")
p1=(0.15,20.0); p2=(0.25,40.0); a,b=0.7,1.3
H1=[hc(complex(r,0),*p1).real for r in RS]; P1=(hc(complex(0,0.5),*p1)+hc(complex(0,-0.5),*p1)).real
H2=[hc(complex(r,0),*p2).real for r in RS]; P2=(hc(complex(0,0.5),*p2)+hc(complex(0,-0.5),*p2)).real
HC=[a*H1[i]+b*H2[i] for i in range(len(RS))]
lhs=W_of_HV(HC,a*P1+b*P2); rhs=a*W_atom(*p1)+b*W_atom(*p2)
print("      W(combination) = %-16.9e"%lhs,flush=True)
print("      a*W1 + b*W2    = %-16.9e   rel diff %.2e"%(rhs,abs(lhs-rhs)/abs(rhs)),flush=True)
print()
print("   CONSEQUENCE: W is linear in h, and admissible h's are NONNEGATIVE combinations of")
print("   atoms, so min over combinations = 0 unless some atom is negative. The atom sweep of")
print("   1210 settings therefore ALREADY covered every nonnegative combination of those atoms.")
print("   Widening the family means new ATOMS, not new combinations.")
print()
print("DONE",flush=True)
