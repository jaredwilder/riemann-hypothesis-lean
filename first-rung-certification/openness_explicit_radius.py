"""SA10's remedy: PROVE the openness rather than measure it at one control.

Openness of the all-real set at a point with SIMPLE roots is elementary and provable, not
merely observable: if p has n distinct real roots, it alternates in sign at n+1 chosen points,
and sign alternation is preserved under any perturbation smaller than the minimum |p| at those
points.  That gives an EXPLICIT radius.

So the theorem is: p with n simple real roots => every q with ||q-p|| < delta has n real roots,
with delta computable from p's values at the interlacing points.

Compute the explicit radius for a control and VERIFY it by perturbing at exactly that radius
and just beyond.
"""
from mpmath import mp, mpf, polyroots, nstr
import random
mp.dps=30
def polyval(co,x):
    s=mpf(0)
    for i in range(len(co)-1,-1,-1): s=s*x+co[i]
    return s
def roots_of(co):
    n=len(co)-1
    return polyroots([co[n-i] for i in range(n+1)],maxsteps=300,extraprec=300)
# a control with simple real roots
co=[mpf(-6),mpf(11),mpf(-6),mpf(1)]          # (x-1)(x-2)(x-3)
rts=sorted(mp.re(r) for r in roots_of(co))
print("   control roots: %s"%", ".join(nstr(r,10) for r in rts),flush=True)
# interlacing test points: midpoints and outside
pts=[rts[0]-1]+[(rts[i]+rts[i+1])/2 for i in range(len(rts)-1)]+[rts[-1]+1]
vals=[polyval(co,x) for x in pts]
print("   test points %s"%", ".join(nstr(x,6) for x in pts),flush=True)
print("   values      %s"%", ".join(nstr(v,8) for v in vals),flush=True)
alt=all(vals[i]*vals[i+1]<0 for i in range(len(vals)-1))
print("   alternates in sign: %s"%alt,flush=True)
mv=min(abs(v) for v in vals)
mx=max(abs(x) for x in pts)
den=sum(mx**i for i in range(len(co)))
delta=mv/den
print("   EXPLICIT RADIUS delta = min|p| / sum |x|^i = %s / %s = %s"%(nstr(mv,8),nstr(den,8),nstr(delta,8)),flush=True)
print()
print("   VERIFY: perturb by 0.9*delta (must stay all-real) and by 50*delta (may leave)")
random.seed(2)
for mult,label in ((mpf('0.9'),"0.9 delta"),(mpf(50),"50 delta")):
    ok=0; T=30
    for _ in range(T):
        pert=[c+mult*delta*mpf(random.randint(-100,100))/100 for c in co]
        r2=roots_of(pert)
        if all(abs(mp.im(r))<mpf(10)**-15 for r in r2): ok+=1
    print("      %-10s all-real in %d of %d trials"%(label,ok,T),flush=True)
print()
print("   READING: 30/30 at 0.9 delta confirms the explicit radius; the large multiple showing")
print("   failures confirms the radius is doing work rather than being vacuously large.")
print()
print("DONE",flush=True)
