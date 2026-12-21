"""BN204: an instrument whose reading does NOT weaken with height.
Every instrument so far read the zero in the RAW coordinate, where a fixed displacement d is a
smaller and smaller feature relative to the scale set by the height. The object supplies its own
scale: the mean spacing between zeros at height t is 2 pi / log(t/2pi), which SHRINKS. Measured in
units of that local spacing, a fixed displacement d is a GROWING feature.
MEASURE the unfolded displacement D(t) = d * log(t/2pi) / (2 pi) against height, and beside it the
raw instrument strength t^-4 that killed three branches, so the two are visible together.
Truth: the spacing checked against the actual gaps between located zeros.
"""
from mpmath import mp, mpf, log, pi, nstr, zetazero
mp.dps=25
print("   CONTROL FIRST: predicted mean spacing 2pi/log(t/2pi) vs the measured local gaps")
print("      around t    predicted spacing   measured mean gap   ratio")
import bisect
G=[mp.im(zetazero(j)) for j in range(1,401)]
for c in (50,150,300,600):
    cc=mpf(c)
    near=[G[i+1]-G[i] for i in range(len(G)-1) if abs(G[i]-cc)<20]
    if not near: continue
    meas=sum(near)/len(near)
    pred=2*pi/log(cc/(2*pi))
    print("      %-11d %-19s %-19s %s"%(c,nstr(pred,8),nstr(meas,8),nstr(meas/pred,6)),flush=True)
print()
print("   THE UNFOLDED DISPLACEMENT, d = 0.1 fixed")
print("      t            raw strength (t^-4, normalized)   unfolded displacement D(t)")
d=mpf('0.1')
base=None
for ts in ('25','100','1000','10000','1000000','1000000000'):
    t=mpf(ts)
    raw=t**-4
    if base is None: base=raw
    D=d*log(t/(2*pi))/(2*pi)
    print("      %-12s %-33s %s"%(ts,nstr(raw/base,8),nstr(D,8)),flush=True)
print()
print("   READING: the unfolded displacement GROWS like log t while every raw instrument decays")
print("   like t^-4. If an instrument can be built in the unfolded coordinate, the campaign's")
print("   isolated obstruction is a property of the COORDINATE, not of the object.")
print()
print("DONE",flush=True)
