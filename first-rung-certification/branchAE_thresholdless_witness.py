"""K857: combine the THRESHOLDLESS discriminant with the EXACT counter that fixes its parity.

Discriminant: sign = (-1)^(#pairs). Thresholdless -- vanishes like margin^2, never has a cutoff.
Blind to EVEN pair counts.
Hermite signature: exact count, but margin-blind (threshold).

The combination the campaign never tried: use the discriminant's MAGNITUDE, not its sign.
|D| ~ C * margin^2 -> it is a continuous witness that a pair is near the axis, with NO threshold,
and it does not care about parity because |D| shrinks whenever ANY pair approaches, odd or even.

TEST: does |D| (normalised against the all-real value) fall for an EVEN number of pairs too?
CONTROL FIRST: all-real configurations must give the largest value.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=50
def disc(r):
    p=mpf(1)
    for i in range(len(r)):
        for j in range(i+1,len(r)):
            p*=mp.re((r[i]-r[j])**2) if False else (r[i]-r[j])**2
    return mp.re(p)
n=8
base=[mpc(mpf(i),0) for i in range(n)]
D0=disc(base)
print("   CONTROL FIRST: all-real reference |D| = %s"%nstr(abs(D0),8),flush=True)
print()
print("   |D| / |D_allreal| as pairs approach the axis   (thresholdless = falls smoothly to 0)")
print("      im         1 pair ratio         2 pairs ratio        4 pairs ratio")
for im in ('1.0','0.3','0.1','0.03','0.01','0.001'):
    t=mpf(im); row=[]
    for k in (1,2,4):
        r=[mpc(mpf(i),0) for i in range(n-2*k)]
        for m in range(k):
            r+=[mpc(mpf(n-2*k+m),t),mpc(mpf(n-2*k+m),-t)]
        row.append(abs(disc(r))/abs(D0))
    print("      %-10s %-20s %-20s %s"%(im,nstr(row[0],8),nstr(row[1],8),nstr(row[2],8)),flush=True)
print()
print("   READING: a ratio falling smoothly toward 0 for BOTH odd and even pair counts is a")
print("   thresholdless, parity-free witness -- the shape K856's seal leaves open.")
print()
print("DONE",flush=True)
