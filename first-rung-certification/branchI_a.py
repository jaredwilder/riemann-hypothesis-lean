"""EPOCH 30 OPENS ON EPOCH 29'S SURVIVING OBLIGATION, and obeys its last law FIRST:
test the candidate instrument against a CONSTRUCTED ADVERSARY BEFORE characterizing it.

The obligation: a region-read quantity that a size-preserving violation CANNOT preserve.
K1049 kills every quantity depending on the set only through its SIZE. The escape is a
quantity that reads the set's POSITIONS while still being reflection-invariant. The natural
candidate is a WEIGHTED count -- the contour integral of z * f'/f, which returns the SUM of the
enclosed zeros, not their number.

ADVERSARY FIRST: the exact count-preserving pair from epoch 29 round 47, which defeated the count.
"""
from mpmath import mp, mpf, mpc, pi, nstr
mp.dps=25
half=mpf(1)/2
def A():
    r=[]
    for g in list(range(1,11))+[12,13,14,15]: r+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    return r
def B():
    r=[]
    for g in list(range(1,11))+[12,15]: r+=[mpc(half,mpf(g)),mpc(half,-mpf(g))]
    z=mpc(half+mpf('0.3'),mpf('13.5'))
    r+=[z,mp.conj(z),1-z,1-mp.conj(z)]
    return r
def moment(R,y0,y1,p,NP=800):
    x0,x1=mpf('-2'),mpf(3)
    tot=mpc(0); c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            z=a+(b-a)*((mpf(k)+half)/NP)
            tot+= (z**p)*sum(1/(z-r) for r in R)*(b-a)/NP
    return tot/(2*pi*mpc(0,1))
a,b=A(),B()
Y0,Y1=mpf('-20.5'),mpf('20.5')
print("   EPOCH 30 R1 -- ADVERSARY FIRST. moments over the GLOBAL region, p=0 is the old count.")
print("      p    truth A (direct sum)        moment A            moment B            separates?")
for p in (0,1,2,3):
    tA=sum(z**p for z in a); tB=sum(z**p for z in b)
    mA=moment(a,Y0,Y1,p); mB=moment(b,Y0,Y1,p)
    okA = abs(mA-tA) < mpf('0.01')*max(1,abs(tA))
    sep = abs(mA-mB) > mpf('0.01')*max(1,abs(mA))
    print("      %-4d %-26s %-19s %-19s %s%s"%(p,nstr(tA,10),nstr(mA,10),nstr(mB,10),
          "YES" if sep else "no"," (moment A != truth -- UNTRUSTED)" if not okA else ""),flush=True)
print()
print("   READING WITHHELD until the truth column is verified against the moment column above.")
print()
print("DONE",flush=True)
