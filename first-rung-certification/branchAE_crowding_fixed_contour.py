"""BN95, with K811's law applied: the question is about CROWDING AT A FIXED CONTOUR.
PROVE ON THE OUTPUT that the crowding changed and the contour did not.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
def count_at(dps,rts,c,R,NP):
    mp.dps=dps
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in rts)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
R=mpf(1); C=mpc(0,0)          # FIXED contour, proved constant in the table
print("   FIXED contour: center 0, radius 1 at EVERY row (K811: the held variable, shown)")
print("   VARIED: n zeros crowded inside it -- spacing 2/n shrinks as n grows")
print("      n     spacing    clearance   expected   d=8      d=15     d=25     d=40    min ok")
for n in (4,8,16,32,64,128):
    mp.dps=60
    s=mpf(2)/(n+1)
    rts=[-1+s*(i+1) for i in range(n)]
    cl=min(abs(abs(r)-R) for r in rts)
    row=[]; best=None
    for d in (8,15,25,40):
        v=count_at(d,rts,C,R,400)
        okd=abs(mp.re(v)-n)<mpf('0.4')
        row.append(mp.re(v))
        if okd and best is None: best=d
    print("      %-5d %-10s %-11s %-10d %-8s %-8s %-8s %-7s %s"%(n,nstr(s,4),nstr(cl,4),n,nstr(row[0],5),nstr(row[1],5),nstr(row[2],5),nstr(row[3],5),best),flush=True)
mp.dps=30
print()
print("   the contour is identical in every row; only the crowding changed.")
print()
print("DONE",flush=True)
