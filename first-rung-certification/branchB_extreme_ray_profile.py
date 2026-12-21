"""SC26's remedy: compute the extreme-ray profile at a resolution the grid supports.

Require >= 20 grid points across the atom: dr <= width/20, width ~ 1/t, so dr <= 1/(20 t).
Report the resolution at every setting and REFUSE any row that fails it.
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
def build(R,N):
    dr=2*R/N
    RS=[-R+dr*i for i in range(N+1)]
    A=[sum(w*math.cos(r*u) for u,w in UW) for r in RS]
    def dgre(r):
        z=complex(0.25,r/2.0); s=0+0j
        while z.real<12: s-=1.0/z; z+=1
        s+=cmath.log(z)-1.0/(2*z)-1.0/(12*z*z)+1.0/(120*z**4)
        return s.real
    DG=[dgre(r) for r in RS]
    return RS,dr,A,DG
def hc(z,t,c): return (cmath.exp(-t*t*(z-c)**2)+cmath.exp(-t*t*(z+c)**2))**2
def W_norm(t,c,RS,dr,A,DG):
    HV=[hc(complex(r,0),t,c).real for r in RS]
    m=sum(HV)*dr
    poles=(hc(complex(0,0.5),t,c)+hc(complex(0,-0.5),t,c)).real
    g0=sum(HV)*dr/(2*math.pi)
    arch=sum(HV[i]*DG[i] for i in range(len(RS)))*dr/(2*math.pi)
    q=sum(HV[i]*A[i] for i in range(len(RS)))*dr/math.pi
    return (poles-g0*math.log(math.pi)+arch-q)/m
print("   profile with the resolution requirement ENFORCED (>= 20 points across the atom)")
RS,dr,A,DG=build(120.0,24000)
print("      grid: half-width 120, %d points, spacing %.5f"%(len(RS),dr),flush=True)
print("      c        t      pts across atom   W_norm          admitted?")
neg=0; adm=0
for c in (0.0,5.0,10.0,14.134725,21.022040,25.010858,28.0,35.0,45.0,60.0,90.0):
    for t in (0.5,1.0):
        width=1.0/t; pts=width/dr
        ok = pts>=20
        w=W_norm(t,c,RS,dr,A,DG) if ok else float('nan')
        if ok:
            adm+=1
            if w<0: neg+=1
        print("      %-8.3f %-6.2f %-17.1f %-15s %s"%(c,t,pts,("%.6e"%w) if ok else "-","yes" if ok else "REFUSED"),flush=True)
print()
print("   admitted rows: %d   negative among them: %d"%(adm,neg),flush=True)
print()
print("DONE",flush=True)
