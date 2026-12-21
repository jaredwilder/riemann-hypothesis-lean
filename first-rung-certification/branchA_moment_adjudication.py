"""K475's discharge: adjudicate the two moment instruments.

Compute the moments m_j(t) = int_0^4 u^{2j} e^{t u^2} Phi(u) du by
  (I) adaptive quadrature at dps 60
  (II) fixed Simpson grid at dps 50
and compare directly, per j.  The one that disagrees with a THIRD, independent setting
(adaptive at dps 90) is the wrong one.
"""
from mpmath import mp, mpf, exp, pi, quad, nstr
def Phi(u):
    s=mpf(0)
    for n in range(1,12):
        n=mpf(n)
        s+=(2*pi**2*n**4*exp(mpf(9)*u)-3*pi*n**2*exp(mpf(5)*u))*exp(-pi*n**2*exp(4*u))
    return s
JS=[0,10,20,30,40,50,59]
def adaptive(dps,deg):
    mp.dps=dps
    return {j: quad(lambda u: u**(2*j)*Phi(u),[0,4],maxdegree=deg) for j in JS}
def simpson(dps,MG):
    mp.dps=dps
    HH=mpf(4)/MG
    UG=[HH*i for i in range(MG+1)]
    WG=[HH/3*(1 if i in (0,MG) else (4 if i%2==1 else 2)) for i in range(MG+1)]
    PHG=[Phi(u) for u in UG]
    return {j: sum(WG[i]*UG[i]**(2*j)*PHG[i] for i in range(MG+1)) for j in JS}
A=adaptive(60,12); B=simpson(50,1600); C=adaptive(90,16)
print("   moment index   adaptive dps60      Simpson dps50       adaptive dps90     A vs C   B vs C")
for j in JS:
    a,b,c=A[j],B[j],C[j]
    ra = abs(a-c)/abs(c) if c!=0 else mpf(0)
    rb = abs(b-c)/abs(c) if c!=0 else mpf(0)
    print("      %3d        %-19s %-19s %-18s %-8s %s"
          %(j,nstr(a,10),nstr(b,10),nstr(c,10),nstr(ra,4),nstr(rb,4)),flush=True)
print()
wa=max(abs(A[j]-C[j])/abs(C[j]) for j in JS if C[j]!=0)
wb=max(abs(B[j]-C[j])/abs(C[j]) for j in JS if C[j]!=0)
print("   worst relative deviation from the reference:  adaptive %s   Simpson %s"%(nstr(wa,6),nstr(wb,6)),flush=True)
print()
print("   VERDICT: the instrument closer to the independent reference is the trustworthy one.")
print("   %s"%("ADAPTIVE is trustworthy, the Simpson grid is NOT." if wa<wb else "SIMPSON is trustworthy, the adaptive route is NOT."),flush=True)
print()
print("DONE",flush=True)
