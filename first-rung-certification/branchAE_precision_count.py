"""BN94: is ANY instrument's PRECISION requirement bounded?

The contour count needs precision set by the clearance (1/log T) -- so its precision requirement
grows like log log T in DIGITS. That is already almost bounded. Measure it exactly:

digits needed ~ log10 of (dynamic range of the integrand) ~ set by max|H'/H| on the contour and
the contour length. Read the ACTUAL digits needed for a correct integer, by lowering mp.dps until
the answer breaks, with the expected value beside every row (SA13).
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
import time
def count_at(dps,rts,c,R,NP):
    mp.dps=dps
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        ld=sum(1/(z-r) for r in rts)
        tot+= ld*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
print("   digits needed for a CORRECT integer count, as the configuration grows")
print("      n roots   expected   digits 8   digits 15   digits 25   min digits ok")
for n in (6,12,24,48):
    mp.dps=30
    rts=[mpf(i)+mpf('0.5') for i in range(n)]
    exp_=n
    row=[]
    best=None
    for d in (8,15,25,40):
        v=count_at(d,rts,mpc(mpf(n)/2,0),mpf(n),200)
        okd = abs(mp.re(v)-exp_)<mpf('0.4')
        row.append((d,mp.re(v),okd))
        if okd and best is None: best=d
    print("      %-9d %-10d %-10s %-11s %-11s %s"%(n,exp_,nstr(row[0][1],6),nstr(row[1][1],6),nstr(row[2][1],6),best),flush=True)
mp.dps=30
print()
print("   READING: if the minimum digits needed stays CONSTANT as n grows, the precision")
print("   requirement is bounded and BN94 is answered in the affirmative.")
print()
print("DONE",flush=True)
