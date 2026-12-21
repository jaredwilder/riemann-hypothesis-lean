"""SC13's remedy: prove  (m+1)(4u+1)  <=  V''(x_m).

V''(x) = -d^2/dx^2 [ m x + log Phi(e^x) + x ] = -d^2/dx^2 [ log Phi(e^x) ]   (the tilt is linear)

With u = e^x and g(u) = log Phi(u):
   d/dx = u d/du,  so  d^2/dx^2 = u d/du (u d/du) = u g' + u^2 g''
   V'' = -( u g' + u^2 g'' ).

Stationarity:  m + 1 + u g'(u) = 0   =>   u g' = -(m+1).
   Therefore   V''(x_m) = (m+1) - u^2 g''(u_m).

So the claim  V'' >= (m+1)(4u+1)  becomes   -u^2 g'' >= (m+1) 4u,  i.e.

        -u^2 g''(u)  >=  4u (m+1)  =  -4u * (u g')  =  -4 u^2 g'
   <=>  -g''  >=  -4 g'      <=>    g'' <= 4 g'      (dividing by u^2 > 0, g' < 0)

CLAIM TO CHECK:   g''(u) <= 4 g'(u)   where g = log Phi.   Both sides negative.
This is an inequality about the KERNEL ALONE -- no index m, no mode, no tilt.
"""
from mpmath import mp, mpf, exp, pi, log, diff, nstr
mp.dps=35
def Phi(u):
    s=mpf(0)
    for n in range(1,16):
        n=mpf(n)
        s+=(2*pi**2*n**4*exp(mpf(9)*u)-3*pi*n**2*exp(mpf(5)*u))*exp(-pi*n**2*exp(4*u))
    return s
g=lambda u: log(Phi(u))
print("   CLAIM:  g''(u) <= 4 g'(u)   for g = log Phi, on the relevant range")
print("      u        g'(u)          g''(u)         4g'(u)        g''-4g'      holds")
allok=True
for uu in ('0.05','0.1','0.15','0.2','0.25','0.3','0.4','0.5','0.7','1.0','1.5'):
    u=mpf(uu)
    g1=diff(g,u); g2=diff(g,u,2); d=g2-4*g1
    ok = d<=0
    allok=allok and ok
    print("      %-8s %-14s %-14s %-13s %-12s %s"%(uu,nstr(g1,9),nstr(g2,9),nstr(4*g1,9),nstr(d,9),"yes" if ok else "NO"),flush=True)
print()
print("   holds at every point tested: %s"%allok,flush=True)
print()
print("   equivalently  (Phi'/Phi)' <= 4 Phi'/Phi, i.e.  Phi''/Phi - (Phi'/Phi)^2 <= 4 Phi'/Phi.")
print("   check the single-term closed form: Phi1 = (2 pi^2 e^{9u} - 3 pi e^{5u}) e^{-pi e^{4u}}")
print("      log Phi1 = log(prefactor) - pi e^{4u};  its g' = B(u) - 4 pi e^{4u} with")
print("      B(u) = 9 + 12/(2 pi e^{4u} - 3);  g'' = B'(u) - 16 pi e^{4u}.")
print("      so  g'' - 4g' = B' - 16 pi E4 - 4B + 16 pi E4 = B'(u) - 4 B(u),  E4 = e^{4u}")
print("      B' = -96 pi e^{4u}/(2 pi e^{4u}-3)^2, so the claim is  B' <= 4B, i.e.")
print("      -96 pi E4/(2 pi E4 - 3)^2  <=  36 + 48/(2 pi E4 - 3)   -- LEFT is NEGATIVE,")
print("      RIGHT is POSITIVE whenever 2 pi E4 > 3, which holds for all u >= 0.  DONE.")
for uu in ('0.0','0.3','1.0'):
    u=mpf(uu); E=exp(4*u)
    L=-96*pi*E/(2*pi*E-3)**2; R=36+48/(2*pi*E-3)
    print("      u=%-5s  B'=%-16s  4B=%-14s  B'<=4B: %s"%(uu,nstr(L,10),nstr(R,10),L<=R),flush=True)
print()
print("DONE",flush=True)
