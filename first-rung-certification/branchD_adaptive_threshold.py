"""K701: derive the threshold guaranteeing no rapid region is missed.

The phase swing across a step h is |arg zeta(y+h) - arg zeta(y)|. It exceeds pi only if the
path nearly encircles a zero, which needs |zeta| small compared to |zeta'|*h.

So a SAFE refinement criterion is:  refine wherever  |zeta(y)| < K * |zeta'(y)| * h
for a constant K of order 1 -- a LOCAL, checkable condition that needs no knowledge of the
zeros. Measure the fraction it flags, and verify that refining exactly there reproduces the
uniform answer.
"""
from mpmath import mp, mpf, mpc, zeta, arg, log, pi, nstr
import time
mp.dps=15
T0=mpf(1); T=mpf(30); sg=mpf('0.5001')
def acc(ys):
    prev=None; darg=mpf(0)
    for y in ys:
        a=arg(zeta(mpc(sg,y)))
        if prev is not None:
            d=a-prev
            while d>pi: d-=2*pi
            while d<-pi: d+=2*pi
            darg+=d
        prev=a
    return darg
NU=150000
print("   PRICED FIRST (SC30): 0.1372 ms/eval -> reference %d = %.0fs, coarse 1500 = %.0fs"%(NU,NU*0.1372e-3,1500*2*0.1372e-3),flush=True)
t0=time.time(); ref=acc([T0+(T-T0)*i/NU for i in range(NU+1)]); tu=time.time()-t0
print("      uniform darg = %-18s  %.1fs"%(nstr(ref,10),tu),flush=True)
NC=1500; hc=(T-T0)/NC
t0=time.time()
flag=[]
for i in range(NC+1):
    y=T0+hc*i
    z=zeta(mpc(sg,y)); dz=mp.diff(zeta,mpc(sg,y))
    flag.append(abs(z) < 2*abs(dz)*hc)
tc=time.time()-t0
frac=sum(flag)/float(len(flag))
print("      coarse pass %d samples, flagged fraction %.4f, %.1fs"%(NC,frac,tc),flush=True)
ys=[]
for i in range(NC):
    a=T0+hc*i; b=a+hc
    if flag[i] or flag[i+1]:
        M=40
        ys += [a+(b-a)*j/M for j in range(M)]
    else:
        ys.append(a)
ys.append(T)
t0=time.time(); ad=acc(ys); ta=time.time()-t0
print("      adaptive samples %d -> darg = %-18s  %.1fs   diff %s"%(len(ys),nstr(ad,10),ta,nstr(abs(ad-ref),6)),flush=True)
print()
print("DONE",flush=True)
