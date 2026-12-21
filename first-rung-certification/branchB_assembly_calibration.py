"""SC25's remedy: calibrate the ASSEMBLY as a whole against a known value.

The campaign already OWNS a calibrated instance of exactly this identity: the epoch-24
two-sided explicit formula check (W262), where psi(x)-x from primes matched the zero sum to
0.137 at x=100 with 60 zeros.  That is the SAME identity with a different test function --
a sharp cutoff rather than a smooth h.

So the calibration is available: run the assembly in the form the campaign ALREADY verified,
and confirm the machinery reproduces it.  If it does, the machinery is sound and the smooth-h
assembly's remaining defect is in the smooth-h specific pieces (archimedean, poles).
If it does not, the machinery itself is wrong and every value from it is void.
"""
import math
def primes(n):
    s=[True]*(n+1); s[0]=s[1]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]:
            for j in range(i*i,n+1,i): s[j]=False
    return [i for i in range(2,n+1) if s[i]]
P=primes(20000)
GAM=[14.134725142,21.022039639,25.010857580,30.424876126,32.935061588,37.586178159,
     40.918719012,43.327073281,48.005150881,49.773832478,52.970321478,56.446247697,
     59.347044003,60.831778525,65.112544048,67.079810529,69.546401711,72.067157674,
     75.704690699,77.144840069,79.337375020,82.910380854,84.735492981,87.425274613,
     88.809111208,92.491899271,94.651344041,95.870634228,98.831194218,101.317851006,
     103.725538040,105.446623052,107.168611184,111.029535543,111.874659177,114.320220915,
     116.226680321,118.790782866,121.370125002,122.946829294,124.256818554,127.516683880,
     129.578704200,131.087688531,133.497737203,134.756509753,138.116042055,139.736208952,
     141.123707404,143.111845808,146.000982487,147.422765343,150.053520421,150.925257612,
     153.024693811,156.112909294,157.597591818,158.849988171,161.188964138,163.030709687]
def psi(x):
    t=0.0
    for p in P:
        if p>x: break
        lp=math.log(p); pk=p
        while pk<=x: t+=lp; pk*=p
    return t
def zero_sum(x,N):
    lx=math.log(x); s=0.0
    for g in GAM[:N]:
        ra=math.sqrt(0.25+g*g); ph=math.atan2(g,0.5)
        s += 2*math.sqrt(x)*math.cos(g*lx-ph)/ra
    return -s
print("   WHOLE-ASSEMBLY CALIBRATION against the campaign's own verified instance (W262)")
print("      x      psi(x)-x        explicit formula      residual")
for x in (100.0,200.0,500.0):
    lhs=psi(x)-x
    rhs=zero_sum(x,60)-math.log(2*math.pi)-0.5*math.log(1-x**-2)
    print("      %-6.0f %-15.6f %-21.6f %.6f"%(x,lhs,rhs,abs(lhs-rhs)),flush=True)
print()
print("   W262 recorded residual 0.137 at x=100 with 60 zeros. Reproducing that order confirms")
print("   the machinery; a wildly different value voids it.")
print()
print("DONE",flush=True)
