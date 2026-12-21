"""BN154: a gap of one tolerates no miscount. Two questions, both measurable:
 (a) what does the separator cost to resolve a gap of one, as the displacement shrinks?
 (b) can the gap be WIDENED by choosing a better region?
K811 one variable per arm; truth computed; expected printed beside every row (SA13).
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
mp.dps=30
half=mpf(1)/2
def model(dd):
    base=[mpc(half,mpf(1)),mpc(half,mpf(-1)),mpc(half,mpf(2)),mpc(half,mpf(-2))]
    if dd==0: return base+[mpc(half,mpf(4)),mpc(half,mpf(-4))]
    z=mpc(half+dd,mpf(4))
    return base+[z,mp.conj(z),1-z,1-mp.conj(z)]
def cnt(roots,c,R,NP):
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in roots)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return mp.re(tot/(2*pi*mpc(0,1)))
print("   ARM (a): samples needed for a CORRECT count, as the displacement shrinks")
print("      d            expected   NP=50   NP=200  NP=800  min NP ok")
c=mpc(half,mpf(4))
for ds in ('0.1','0.01','0.001','0.0001'):
    dd=mpf(ds); rts=model(dd); R=mpf('0.5'); row=[]; best=None
    for NP in (50,200,800):
        v=cnt(rts,c,R,NP); ok=abs(v-2)<mpf('0.4'); row.append(nstr(v,6))
        if ok and best is None: best=NP
    print("      %-12s %-10d %-7s %-7s %-7s %s"%(ds,2,row[0],row[1],row[2],best),flush=True)
print()
print("   ARM (b): can the gap be widened? count in a disc holding k reflected pairs")
print("      pairs off-line   on-line count   off-line count   gap")
for kk in (1,2,3):
    base=[mpc(half,mpf(1)),mpc(half,mpf(-1))]
    onr=base+[mpc(half,mpf(4)+mpf(i)/10) for i in range(kk)]+[mpc(half,-(mpf(4)+mpf(i)/10)) for i in range(kk)]
    off=list(base)
    for i in range(kk):
        z=mpc(half+mpf('0.05'),mpf(4)+mpf(i)/10)
        off+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    R=mpf('0.5')
    a=cnt(onr,c,R,800); b=cnt(off,c,R,800)
    print("      %-16d %-15s %-16s %s"%(kk,nstr(a,6),nstr(b,6),nstr(b-a,6)),flush=True)
print()
print("DONE",flush=True)
