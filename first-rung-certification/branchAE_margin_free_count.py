"""SA13 applied: EXPECTED value printed beside every measurement.
Repaired: the winding number is (1/2pi i) * contour integral of H'/H; with z = c + R e^{i t},
dz = i R e^{i t} dt, so the integrand is H'/H * i R e^{i t} and the count is
(1/2 pi i) * INT = (1/2 pi) * Im-free... take the whole complex integral then divide by 2 pi i.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
import time
mp.dps=30
def mk(rts):
    def logder(x):
        return sum(1/(x-r) for r in rts)   # H'/H
    return logder
def count(rts,c,R,NP):
    ld=mk(rts); tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= ld(z)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return tot/(2*pi*mpc(0,1))
base=[mpf(1),mpf(2),mpf(3),mpf(4)]
print("   contour count; EXPECTED printed beside every measurement (SA13)")
print("      separation   expected   NP=40        NP=80        NP=160       max err")
for e in (2,6,10,15,20):
    d=mpf(10)**(-e)
    rts=base+[mpf(5),mpf(5)+d]
    row=[count(rts,mpc(3,0),mpf(20),NP) for NP in (40,80,160)]
    err=max(abs(x-6) for x in row)
    print("      1e-%-10d %-10d %-12s %-12s %-12s %s"%(e,6,nstr(mp.re(row[0]),8),nstr(mp.re(row[1]),8),nstr(mp.re(row[2]),8),nstr(err,6)),flush=True)
print()
print("   and a contour EXCLUDING the close pair: expected 4")
for e in (2,15):
    d=mpf(10)**(-e)
    rts=base+[mpf(5),mpf(5)+d]
    v=count(rts,mpc(mpf('2.5'),0),mpf(2),160)
    print("      sep 1e-%-8d expected %-9d got %-14s err %s"%(e,4,nstr(mp.re(v),8),nstr(abs(v-4),6)),flush=True)
print()
print("DONE",flush=True)
