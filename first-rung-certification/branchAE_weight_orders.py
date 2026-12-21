"""SA15 applied: evaluate the candidate SYMBOLICALLY on the simplest case FIRST.

Candidate family: weighted moments  M_f = (1/2pi i) INT f(z) H'/H dz = sum_j f(z_j).
Simplest case check (2 roots, f(z)=z^2): M = z1^2 + z2^2. NOT identically zero. Good.

For a conjugate pair a +- i*t and its real partner a +- e:
  complex:  (a+it)^2 + (a-it)^2 = 2a^2 - 2t^2
  real:     (a+e)^2 + (a-e)^2   = 2a^2 + 2e^2
  difference = -2(t^2 + e^2)   -- SECOND order in t again.
With f(z)=z:  complex 2a, real 2a -- IDENTICAL, no response at all.

So power moments are second order at best. The FIRST-order-responsive f must be singular
near the axis. Try f(z) = 1/(z - x0) for a fixed real probe point x0: then M = sum_j 1/(z_j - x0),
and a pair at a +- it contributes 2(a-x0)/((a-x0)^2 + t^2) -- FIRST order in t^2 but with a
DENOMINATOR that blows up when a -> x0. Scanning x0 makes it a location-free detector.

VERIFY the hand computation numerically FIRST, then measure the response order.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=40
a=mpf(3); t=mpf('0.01'); e=mpf('0.05')
print("   STEP 0 (SA15): verify the hand computation on the 2-root case")
for tag,f in (("f=z",lambda z: z),("f=z^2",lambda z: z**2)):
    cx=f(mpc(a,t))+f(mpc(a,-t)); rl=f(mpc(a+e,0))+f(mpc(a-e,0))
    print("      %-7s complex %-22s real %-22s diff %s"%(tag,nstr(mp.re(cx),12),nstr(mp.re(rl),12),nstr(abs(cx-rl),6)),flush=True)
print("      predicted f=z^2 diff = 2(t^2+e^2) = %s"%nstr(2*(t*t+e*e),6),flush=True)
print()
print("   STEP 1: f(z)=1/(z-x0), response order in t, x0 scanned")
print("      x0        t=1e-2 resp        t=1e-3 resp        t=1e-4 resp        order")
for x0s in ('2.0','2.9','2.99'):
    x0=mpf(x0s); vals=[]
    for ts in ('0.01','0.001','0.0001'):
        tt=mpf(ts)
        cx=1/(mpc(a,tt)-x0)+1/(mpc(a,-tt)-x0)
        rl=1/(mpc(a+e,0)-x0)+1/(mpc(a-e,0)-x0)
        vals.append(abs(cx-rl))
    o=mp.log(vals[0]/vals[2])/mp.log(mpf(100))
    print("      %-9s %-18s %-18s %-18s %s"%(x0s,nstr(vals[0],8),nstr(vals[1],8),nstr(vals[2],8),nstr(o,5)),flush=True)
print()
print("   READING: order ~0 means the response SATURATES (does not vanish with t) -- a witness")
print("   whose cross terms respond at zeroth order, which is what BN124 asks for.")
print()
print("DONE",flush=True)
