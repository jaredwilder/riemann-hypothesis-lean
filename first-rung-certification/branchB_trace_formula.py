"""K581: the MODULATED test function.

h(r) = exp(-(r-c)^2/(2s^2)) + exp(-(r+c)^2/(2s^2))   -- even, concentrated at +/- c.
Its transform: g(u) = s*sqrt(2/pi)*exp(-s^2 u^2/2)*cos(c u).

Now s can be SMALL (so g is wide in u and reaches log p) while c is LARGE (so h sits on the
ordinates).  The two demands are decoupled: c handles the ordinates, s handles the primes.

Test with c near the ordinate cluster and s of order 1, print everything in exponential form,
and report both sides.
"""
import math
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(200000)
GAM=[14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,
     40.918719012,43.327073281,48.005150881,49.773832478,52.970321478,56.446247697,
     59.347044003,60.831778525,65.112544048,67.079810529,69.546401711,72.067157674,
     75.704690699,77.144840069,79.337375020,82.910380854,84.735492981,87.425274613,
     88.809111208,92.491899271,94.651344041,95.870634228,98.831194218,101.317851006]
def h(r,c,s): return math.exp(-((r-c)**2)/(2*s*s))+math.exp(-((r+c)**2)/(2*s*s))
def g(u,c,s): return s*math.sqrt(2/math.pi)*math.exp(-s*s*u*u/2)*math.cos(c*u)
def zero_side(c,s): return 2*sum(h(x,c,s) for x in GAM)
def prime_side(c,s):
    tot=0.0
    for p in P:
        lp=math.log(p); k=1
        while p**k<=200000:
            u=k*lp
            tot += lp/(p**(k/2.0))*g(u,c,s)
            k+=1
    return -2*tot
print("   modulated test function: c centres on the ordinates, s controls the transform width")
print("      c       s      zero side        prime side       ratio |prime|/|zero|")
for c,s in ((14.13,1.0),(25.0,1.0),(50.0,1.0),(14.13,0.5),(25.0,0.5),(50.0,2.0)):
    z=zero_side(c,s); q=prime_side(c,s)
    print("      %-7.2f %-6.2f %-16.6e %-16.6e %.4e"%(c,s,z,q,abs(q)/max(abs(z),1e-300)),flush=True)
print()
print("   READING: both sides of the same order means the modulated function decouples the two")
print("   scales and the trace-formula rung is buildable.")
print()
print("DONE",flush=True)
