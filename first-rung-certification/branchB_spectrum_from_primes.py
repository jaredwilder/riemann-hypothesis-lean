"""K539's open: the HANDLE.  Screen candidates on the three sealed laws before spending.

The error's VALUE is consistent with RH and with weaker statements alike.  What else does the
lane compute exactly?

  H1  the error's SIGN pattern / oscillation frequency.  Under RH the error is a sum of waves
      at frequencies gamma_k; a wave at a frequency NOT in the zero set would be an off-line
      zero's signature.  => compute the error's spectrum in log x and compare its peaks against
      the tabulated gammas.  This is a test that VARIES (K526) and is NOT the target restated
      (K515), because a spectrum is not a bound.

  Screen: does the spectrum of psi(x)-x over log x actually show peaks at the gammas?
  Calibrate first on the known answer: the first few gammas are 14.13, 21.02, 25.01.
"""
import math
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(300000)
LOGP=[(p,math.log(p)) for p in P]
def psi(x):
    t=0.0
    for p,lp in LOGP:
        if p>x: break
        pk=p
        while pk<=x: t+=lp; pk*=p
    return t
# sample the normalized error on a log grid
A,B,M=math.log(100.0),math.log(300000.0),4000
us=[A+(B-A)*i/M for i in range(M+1)]
f=[]
for u in us:
    x=math.exp(u)
    f.append((psi(x)-x)/math.sqrt(x))
# periodogram in u
def power(g):
    c=sum(f[i]*math.cos(g*us[i]) for i in range(len(us)))
    s=sum(f[i]*math.sin(g*us[i]) for i in range(len(us)))
    return (c*c+s*s)/len(us)**2
print("   periodogram of (psi(x)-x)/sqrt(x) in u = log x")
print("   CALIBRATION: peaks should sit at the zeta ordinates 14.1347, 21.0220, 25.0109, 30.4249")
grid=[g/40.0 for g in range(400,1600)]
pw=[(power(g),g) for g in grid]
# SA9 remedy: LOCAL maxima with a declared separation of 1.0 in frequency
loc=[]
for i in range(1,len(pw)-1):
    if pw[i][0]>pw[i-1][0] and pw[i][0]>pw[i+1][0]:
        loc.append(pw[i])
loc.sort(reverse=True)
top=[]
for pz,g in loc:
    if all(abs(g-h)>1.0 for _,h in top):
        top.append((pz,g))
    if len(top)>=8: break
print("      local maxima, separation 1.0 (SA9 remedy):",flush=True)
for pz,g in top:
    print("         gamma = %-8.3f  power = %.6e"%(g,pz),flush=True)
print()
known=[14.1347,21.0220,25.0109,30.4249,32.9351,37.5862]
print("      known ordinate   nearest found peak   |diff|")
for k in known:
    best=min(top,key=lambda t: abs(t[1]-k))
    print("      %-16.4f %-20.2f %.3f"%(k,best[1],abs(best[1]-k)),flush=True)
print()
print("DONE",flush=True)
