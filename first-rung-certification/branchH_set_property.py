"""BN164: the discharge condition -- an invariant whose relation to Re(z) is NOT an identity.

Every candidate so far was a function OF THE POINT. A function of the point can only combine
Re and Im, so any separator built from it is a relation in Re -- that is why the identity keeps
appearing. The escape must be a quantity attached to the ZERO SET, not to a point.

Candidate never tried: the COUNT of zeros in a reflection-closed region is such a quantity --
it is attached to the SET and it separated (round 2). Its relation to Re(z) is NOT an identity
because it is an integer and Re(z) is continuous.

VERIFY that claim: show the count is constant under moves that change Re(z), and changes under
moves that do not change any single Re(z) but add a pair. If both hold, the count is not a
function of any point's Re.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
mp.dps=25
half=mpf(1)/2
def cnt(roots,c,R,NP=400):
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        tot+= sum(1/(z-r) for r in roots)*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return mp.re(tot/(2*pi*mpc(0,1)))
c=mpc(half,mpf(4)); R=mpf('0.5')
print("   TEST A: does the count change when Re(z) of an enclosed zero changes, pairing kept?")
print("      d        Re of the pair      count")
for ds in ('0.02','0.08','0.2'):
    d=mpf(ds)
    z=mpc(half+d,mpf(4))
    rts=[z,mp.conj(z),1-z,1-mp.conj(z)]
    print("      %-8s %-19s %s"%(ds,nstr(mp.re(z),6),nstr(cnt(rts,c,R),6)),flush=True)
print()
print("   TEST B: does the count change when a PAIR is added with no existing Re changed?")
print("      config                              count")
base=[mpc(half,mpf(4)),mpc(half,-mpf(4))]
print("      one on-line zero at height 4        %s"%nstr(cnt(base,c,R),6),flush=True)
z=mpc(half+mpf('0.05'),mpf(4)+mpf('0.1'))
print("      plus one off-line pair nearby       %s"%nstr(cnt(base+[z,mp.conj(z),1-z,1-mp.conj(z)],c,R),6),flush=True)
print()
print("   READING: constant in TEST A and changing in TEST B means the count is a property of")
print("   the SET, not a function of any point's real part -- the first such quantity.")
print()
print("DONE",flush=True)
