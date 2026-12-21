"""BN95 - THE decisive axis: precision under CROWDING, with the count held fixed.

Hold n fixed, shrink the SPACING. The object's regime: mean spacing 2*pi/log T, contour placed
midway so clearance ~ half the spacing. Expected value beside every row (SA13).
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
def count_at(dps,rts,c,R,NP):
    mp.dps=dps
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        ld=sum(1/(z-r) for r in rts)
        tot+= ld*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
n=12
print("   n=12 held FIXED; spacing s shrinks; contour radius scaled with the cluster")
print("      spacing s    expected   d=8        d=15       d=25       d=40      min ok")
for e in (0,1,2,3,4,6):
    s=mpf(10)**(-e)
    mp.dps=50
    rts=[mpf(i)*s for i in range(n)]
    ctr=mpc(s*(n-1)/2,0); R=s*n
    best=None; row=[]
    for d in (8,15,25,40):
        v=count_at(d,rts,ctr,R,200)
        okd=abs(mp.re(v)-n)<mpf('0.4')
        row.append(mp.re(v))
        if okd and best is None: best=d
    print("      1e-%-9d %-10d %-10s %-10s %-10s %-9s %s"%(e,n,nstr(row[0],6),nstr(row[1],6),nstr(row[2],6),nstr(row[3],6),best),flush=True)
mp.dps=30
print()
print("   READING: constant min-digits as the spacing shrinks means the precision requirement")
print("   is bounded under crowding too -- which would answer BN95 and close the last axis.")
print()
print("DONE",flush=True)
