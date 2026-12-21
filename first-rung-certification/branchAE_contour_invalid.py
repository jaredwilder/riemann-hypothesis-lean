"""BN90: a margin-INDEPENDENT way to compute an integer count.

Every count so far read a configuration and paid for resolution. The classical margin-free count
is the ARGUMENT PRINCIPLE on a contour that stays AWAY from the zeros: the number of zeros inside
equals a contour integral, and the integrand's difficulty is set by the CONTOUR's distance from
the zeros -- NOT by how close two interior zeros are to each other.

That is the key structural difference the campaign has not tested: two zeros a quadrillionth apart
are counted as 2 by a contour that passes nowhere near them, at no extra cost.

TEST IT: count roots of an exactly-known polynomial by contour integration, with interior roots
driven arbitrarily close together, and read the cost (sample count needed) against the separation.
"""
from mpmath import mp, mpf, mpc, quad, nstr, exp, pi
import time
mp.dps=30
def mkpoly(rts):
    def H(x):
        p=mpc(1)
        for r in rts: p*=(x-r)
        return p
    def Hp(x):
        s=mpc(0)
        for i in range(len(rts)):
            t=mpc(1)
            for j in range(len(rts)):
                if j!=i: t*=(x-rts[j])
            s+=t
        return s
    return H,Hp
def count(rts,R,NP):
    H,Hp=mkpoly(rts)
    c=mpc(0)
    tot=mpf(0); prev=None
    for k in range(NP+1):
        th=2*pi*k/NP
        z=mpc(5,0)+R*exp(mpc(0,1)*th)
        v=Hp(z)/H(z)*R*exp(mpc(0,1)*th)*mpc(0,1)
        if prev is not None: tot+= mp.re((v+prev)/2*(2*pi/NP))
        prev=v
    return tot/(2*pi)
print("   contour count of interior roots; cost vs the INTERIOR separation")
print("      separation    NP=40       NP=80       NP=160      time")
base=[mpf(1),mpf(2),mpf(3),mpf(4)]
for e in (2,6,10,15,20):
    d=mpf(10)**(-e)
    rts=base+[mpf(5),mpf(5)+d]
    t0=time.time()
    row=[]
    for NP in (40,80,160):
        row.append(count(rts,mpf(20),NP))
    print("      1e-%-11d %-11s %-11s %-11s %.1fs"%(e,nstr(row[0],6),nstr(row[1],6),nstr(row[2],6),time.time()-t0),flush=True)
print()
print("   READING: the same NP giving 6 at EVERY separation means the cost is set by the")
print("   contour's distance from the zeros, not by the interior margin -- BN90 answered.")
print()
print("DONE",flush=True)
