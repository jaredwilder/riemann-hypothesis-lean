"""K989: is the growing evaluation factor an artifact of a ROOT-DEFINED model?

Test on a function given ANALYTICALLY whose zeros grow with the box: sin(pi z), whose zeros are
the integers. Its logarithmic derivative is pi*cot(pi z) -- ONE evaluation, no sum over zeros.
So the evaluation factor is CONSTANT by construction, and only the sample count can grow.

K811: box height the only variable. SC33: truth is the integer count in the box. Boundedness law:
push to failure.
"""
from mpmath import mp, mpf, mpc, nstr, cot, pi
import time
mp.dps=25
def box_count_analytic(x0,x1,y0,y1,NP):
    tot=mpc(0)
    c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            t=(mpf(k)+mpf('0.5'))/NP
            z=a+(b-a)*t
            tot+= pi*cot(pi*z)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
print("   ANALYTIC evaluation (pi*cot(pi z)): ONE call per sample, no sum over zeros")
print("      box height   true zeros   min NP   evaluations   time")
for H in (4,8,16,32,64):
    x0,x1,y0,y1=mpf('0.5'),mpf(2)+mpf('0.5'),mpf('-0.5'),mpf(H)+mpf('0.5')
    true=sum(1 for k in range(-1,H+2) if x0<k<x1 and y0<0<y1) if False else 2  # zeros are integers on the REAL axis
    # zeros of sin(pi z) are integers z=n (real). In the box Re in (0.5,2.5), Im in (-0.5,H+0.5):
    true=sum(1 for n in range(0,4) if x0<n<x1 and y0<0<y1)
    t0=time.time(); best=None; NP=25
    while NP<=3200:
        v=box_count_analytic(x0,x1,y0,y1,NP)
        if abs(v-true)<mpf('0.4'): best=NP; break
        NP*=2
    print("      %-12d %-12d %-8s %-13s %.1fs"%(H,true,best if best else ">3200",(4*best if best else "-"),time.time()-t0),flush=True)
print()
print("   READING: the evaluation factor is CONSTANT here by construction. If min NP is also")
print("   constant, the TOTAL cost is bounded -- and K990's product argument does not bite.")
print()
print("DONE",flush=True)
