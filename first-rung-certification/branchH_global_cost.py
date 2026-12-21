"""BN156: MEASURE the global cost -- minimum samples for a correct box count vs box height.
K811: box height the only variable. SC33: truth counted. Boundedness law: push to failure.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=25
half=mpf(1)/2
def model(n):
    r=[]
    for i in range(1,n+1):
        r+=[mpc(half,mpf(i)),mpc(half,-mpf(i))]
    z=mpc(half+mpf('0.05'),mpf(n)+half)
    return r+[z,mp.conj(z),1-z,1-mp.conj(z)]
def box_count(roots,x0,x1,y0,y1,NP):
    tot=mpc(0)
    c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            t=(mpf(k)+half)/NP
            z=a+(b-a)*t
            tot+= sum(1/(z-r) for r in roots)*(b-a)/NP
    return mp.re(tot/(2*mp.pi*mpc(0,1)))
print("   minimum samples PER SIDE for a correct box count, vs box height  (K811)")
print("      n     true    min NP     NP/n     time-ish")
import time
for n in (4,8,16,32):
    rts=model(n)
    x0,x1,y0,y1=mpf('-1'),mpf(2),mpf('0.5'),mpf(n)+mpf(1)
    true=sum(1 for r in rts if x0<mp.re(r)<x1 and y0<mp.im(r)<y1)
    best=None; t0=time.time()
    NP=25
    while NP<=6400:
        v=box_count(rts,x0,x1,y0,y1,NP)
        if abs(v-true)<mpf('0.4'): best=NP; break
        NP*=2
    print("      %-5d %-7d %-10s %-8s %.1fs"%(n,true,best if best else ">6400",nstr(mpf(best)/n,5) if best else "-",time.time()-t0),flush=True)
print()
print("   READING: a CONSTANT NP/n is linear cost in the height; a constant NP is bounded cost.")
print()
print("DONE",flush=True)
