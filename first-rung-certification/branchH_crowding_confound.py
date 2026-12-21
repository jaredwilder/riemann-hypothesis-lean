"""BN158: the single wall -- does the bounded cost survive CROWDING zeros?
K811: the zero spacing is the only variable; enclosed count held FIXED and PRINTED (SC35).
Analytic evaluation: use sin(pi z / s) whose zeros are spaced s apart -- one call per sample.
Boundedness law: push the spacing down until the cost moves or the run fails.
"""
from mpmath import mp, mpf, mpc, nstr, cot, pi
import time
mp.dps=30
def cnt(s,x0,x1,y0,y1,NP):
    tot=mpc(0)
    c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            t=(mpf(k)+mpf('0.5'))/NP
            z=a+(b-a)*t
            tot+= (pi/s)*cot(pi*z/s)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
print("   CROWDING: zeros spaced s apart, ENCLOSED COUNT held at 8 and printed (SC35/K811)")
print("      spacing s     enclosed   clearance   min NP    total evals")
for e in (0,1,2,3,4):
    s=mpf(10)**(-e)
    # enclose exactly 8 zeros: z = k*s for k=1..8 ; box from s/2 to 8.5*s
    x0,x1=s/2,mpf('8.5')*s
    y0,y1=-s/2,s/2
    enclosed=8
    clearance=s/2
    best=None; NP=25
    while NP<=6400:
        v=cnt(s,x0,x1,y0,y1,NP)
        if abs(v-enclosed)<mpf('0.4'): best=NP; break
        NP*=2
    print("      1e-%-11d %-10d %-11s %-9s %s"%(e,enclosed,nstr(clearance,6),best if best else ">6400",(4*best if best else "-")),flush=True)
print()
print("   READING: the box SCALES with s here, so the clearance-to-scale ratio is fixed and a")
print("   constant NP is scale invariance, NOT crowding resistance. The crowding test needs the")
print("   box FIXED while the spacing shrinks -- next round.")
print()
print("DONE",flush=True)
