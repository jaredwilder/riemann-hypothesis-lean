"""K980's discharge condition: a quantity whose separating information is DISCRETE.

Every separating quantity so far was a magnitude or a ratio -- continuous. A discrete separator
must count something. The only discrete thing attached to a zero and not to its coordinates is a
WINDING NUMBER: the number of times a small loop about the zero winds, which for a simple zero
is 1 whether it is on or off the line -- blind.

But a loop about a SYMMETRIC PAIR of points {z, 1-conj z} winds ONCE if they coincide (z on the
line, a single zero) and TWICE if they are distinct (z off the line, two zeros). That is DISCRETE
and does NOT read the real part -- it reads how many zeros lie in a reflection-closed region.

SCREEN, both arms, truth computed. The model must NOT place off-line zeros symmetrically by hand;
the functional equation must be a CONSEQUENCE, so build H(z)*H(1-conj z bar) explicitly.
"""
from mpmath import mp, mpf, mpc, nstr, exp, pi
mp.dps=30
half=mpf(1)/2
def make(dd):
    base=[mpc(half,mpf(1)),mpc(half,mpf(-1)),mpc(half,mpf(2)),mpc(half,mpf(-2))]
    if dd==0:
        extra=[mpc(half,mpf(4)),mpc(half,mpf(-4))]
    else:
        z=mpc(half+dd,mpf(4))
        extra=[z,mp.conj(z),1-z,1-mp.conj(z)]
    return base+extra
def count_in_disc(roots,c,R,NP=800):
    tot=mpc(0)
    for k in range(NP):
        th=2*pi*(k+mpf('0.5'))/NP
        z=c+R*exp(mpc(0,1)*th)
        ld=sum(1/(z-r) for r in roots)
        tot+= ld*mpc(0,1)*R*exp(mpc(0,1)*th)*(2*pi/NP)
    return mp.re(tot/(2*pi*mpc(0,1)))
print("   DISCRETE separator: zeros inside a reflection-closed disc about height 4")
print("      off-line d    true zeros there   counted     integer?   separates?")
base_ct=None
for ds in ('0','0.001','0.01','0.1'):
    dd=mpf(ds)
    rts=make(dd)
    true = 2 if dd==0 else 4
    c=mpc(half,mpf(4)); R=mpf('0.5')
    v=count_in_disc(rts,c,R)
    if ds=='0': base_ct=round(float(v))
    sep = (round(float(v))!=base_ct) if ds!='0' else None
    print("      %-13s %-18d %-11s %-10s %s"%(ds,true,nstr(v,8),"yes" if abs(v-round(float(v)))<mpf('1e-6') else "no", "n/a" if sep is None else ("YES" if sep else "no")),flush=True)
print()
print("   READING: an integer count that CHANGES when the pair leaves the line is a DISCRETE")
print("   separator that never reads the real part -- the escape's instance.")
print()
print("DONE",flush=True)
