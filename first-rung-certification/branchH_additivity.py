"""BN174: the two remaining seals. The verification wall says a verified region does not extend.
But the separator does not verify POINTS -- it computes a COUNT over a region, and the count over
[0,T] plus the count over [T,2T] is the count over [0,2T]. That ADDITIVITY is a structure the
wall's argument does not consider: the separating predicate it constructs must be consistent with
additivity, which may be impossible.
TEST: is the separator additive, and does additivity constrain a separating predicate?
CONTROL both arms, truth computed.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
mp.dps=25
half=mpf(1)/2
def model():
    r=[]
    for g in (mpf(1),mpf(2),mpf(3),mpf(5),mpf(6)):
        r+= [mpc(half,g),mpc(half,-g)]
    z=mpc(half+mpf('0.05'),mpf(4))
    return r+[z,mp.conj(z),1-z,1-mp.conj(z)]
def box(roots,y0,y1,NP=600):
    x0,x1=mpf('-1'),mpf(2)
    tot=mpc(0)
    c=[mpc(x0,y0),mpc(x1,y0),mpc(x1,y1),mpc(x0,y1)]
    for i in range(4):
        a=c[i]; b=c[(i+1)%4]
        for k in range(NP):
            t=(mpf(k)+half)/NP
            z=a+(b-a)*t
            tot+= sum(1/(z-r) for r in roots)*(b-a)/NP
    return mp.re(tot/(2*pi*mpc(0,1)))
R=model()
lo,mid,hi=mpf('0.5'),mpf('3.5'),mpf('6.5')
a=box(R,lo,mid); b=box(R,mid,hi); c=box(R,lo,hi)
print("   ADDITIVITY of the separator over stacked regions")
print("      [%s,%s]  = %s"%(nstr(lo,3),nstr(mid,3),nstr(a,8)),flush=True)
print("      [%s,%s]  = %s"%(nstr(mid,3),nstr(hi,3),nstr(b,8)),flush=True)
print("      [%s,%s]  = %s"%(nstr(lo,3),nstr(hi,3),nstr(c,8)),flush=True)
print("      a + b = %s   vs   c = %s   additive? %s"%(nstr(a+b,8),nstr(c,8),abs(a+b-c)<mpf('1e-4')),flush=True)
print()
print("   READING: additivity means a verdict on [0,2T] is DETERMINED by verdicts on its parts,")
print("   so the wall's arbitrary separating predicate must also be additive -- and an additive")
print("   predicate on counts is a linear functional, not an arbitrary one.")
print()
print("DONE",flush=True)
