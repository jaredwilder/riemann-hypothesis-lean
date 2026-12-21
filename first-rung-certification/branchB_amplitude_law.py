"""K550's live clause: computation as a source of STRUCTURE, not decision.

The six ordinates came out of the primes.  What ELSE does the spectrum carry that is structural
rather than decisional?  Screen three, before spending:

  S1  the peak WIDTHS -- under RH each wave has constant amplitude, so the periodogram peak is
      the window's own transform; a width EXCEEDING that would be a growing amplitude.
      This is a structure question with a known-answer calibration (the window width).
  S2  the relative POWERS -- should scale as 1/|rho|^2; a deviation is structural information.
  S3  the peak POSITIONS beyond the tabulated range -- prediction, testable against tables.

S2 is the cheapest with an exact prediction.  Test it: power_k * |rho_k|^2 should be constant.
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
A,B,M=math.log(100.0),math.log(300000.0),4000
us=[A+(B-A)*i/M for i in range(M+1)]
f=[(psi(math.exp(u))-math.exp(u))/math.sqrt(math.exp(u)) for u in us]
def power(g):
    c=sum(f[i]*math.cos(g*us[i]) for i in range(len(us)))
    s=sum(f[i]*math.sin(g*us[i]) for i in range(len(us)))
    return (c*c+s*s)/len(us)**2
GAM=[14.134725,21.022040,25.010858,30.424876,32.935062,37.586178,40.918719,43.327073]
print("   S2: peak power times |rho|^2 should be CONSTANT (prediction from the explicit formula)")
print("      gamma        power           |rho|^2        power*|rho|^2     ratio to first")
vals=[]
for g in GAM:
    # refine the peak locally
    best=max(((power(g+d/1000.0), g+d/1000.0) for d in range(-60,61)))
    p,gp=best
    r2=0.25+g*g
    vals.append(p*r2)
    print("      %-12.6f %-15.6e %-14.2f %-17.6e %s"
          %(g,p,r2,p*r2,"%.3f"%(p*r2/vals[0])),flush=True)
print()
spread=max(vals)/min(vals)
print("   spread of power*|rho|^2 across eight ordinates: %.3f"%spread,flush=True)
print("   READING: a spread near 1 confirms the explicit formula's amplitude law from primes")
print("   alone; a large spread means the window or the range dominates and the test is not yet")
print("   measuring the amplitudes.")
print()
print("DONE",flush=True)
