"""SC35 applied: the VARIED quantity is printed. Function whose zeros grow ALONG the box:
sin(pi z) with the box grown along the REAL axis -- zeros at every integer inside it.
Evaluation is pi*cot(pi z): ONE call per sample, independent of how many zeros are enclosed.
"""
from mpmath import mp, mpf, mpc, nstr, cot, pi
import time
mp.dps=25
def cnt(x0,x1,y0,y1,NP):
    tot=mpc(0)
    c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            t=(mpf(k)+mpf('0.5'))/NP
            z=a+(b-a)*t
            tot+= pi*cot(pi*z)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
print("   box grown along the REAL axis; ENCLOSED COUNT printed (SC35)")
print("      width W   ENCLOSED zeros   min NP   total evals   time")
for W in (4,8,16,32,64):
    x0,x1=mpf('0.5'),mpf(W)+mpf('0.5')
    y0,y1=mpf('-0.5'),mpf('0.5')
    enclosed=sum(1 for n in range(0,W+2) if x0<n<x1)
    t0=time.time(); best=None; NP=25
    while NP<=12800:
        v=cnt(x0,x1,y0,y1,NP)
        if abs(v-enclosed)<mpf('0.4'): best=NP; break
        NP*=2
    print("      %-9d %-16d %-8s %-13s %.1fs"%(W,enclosed,best if best else ">12800",(4*best if best else "-"),time.time()-t0),flush=True)
print()
print("   READING: enclosed count GROWS by design. If min NP grows with it, the sampling cost")
print("   is not bounded after all; if it stays flat, the total cost is bounded.")
print()
print("DONE",flush=True)
