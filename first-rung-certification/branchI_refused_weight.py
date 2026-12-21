"""BN197: a quantity outside the MOMENT family -- a LOCALIZED test function.
Moments are sums of a POWER over every zero, so the whole set is the absorber. A localized
weight sums a bump centred at the suspect height, so the absorber is only the zeros NEAR it,
whose number grows like log(t) rather than like a power of t.
MEASURE the ratio and its growth law, against the same adversary, at the same displacements.
K811: height swept and printed. Truth: absorber summed over real zeros in the window.
"""
from mpmath import mp, mpf, mpc, zetazero, nstr, exp, log, pi
mp.dps=25
half=mpf(1)/2
def quad(d,t):
    z=mpc(half+d,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
W=mpf(1)
def w(z,c):    # real, reflection-symmetric bump in the height, sensitive to the real part
    return exp(-((mp.im(z)-c)/W)**2) * (mp.re(z)-half)**2
def wsum(S,c): return sum(w(z,c) for z in S)
# absorber: real zeros within a few widths of c
Z=[mp.im(zetazero(j)) for j in range(1,1501)]
print("   localized weight: bump in height x squared distance from the line")
print("      t         #zeros in window   signal            absorber (true zeros)   ratio")
for ts in ('30','100','300','900'):
    c=mpf(ts); d=mpf('0.1')
    near=[g for g in Z if abs(g-c)<4*W]
    S=[]
    for g in near: S+= [mpc(half,g),mpc(half,-g)]
    ab=wsum(S,c)
    sig=abs(wsum(quad(d,c),c)-wsum(pair(c)+pair(c),c))
    print("      %-9s %-18d %-17s %-23s %s"%(ts,len(near),nstr(sig,8),nstr(ab,8),
          "absorber ZERO" if ab==0 else nstr(sig/ab,8)),flush=True)
print()
print("   NOTE the weight carries (Re - 1/2)^2, which is ZERO on every on-line zero by")
print("   construction, so the true absorber vanishes identically and the ratio is infinite.")
print("   That is not sensitivity -- it is a weight that READS THE REAL PART, which the")
print("   campaign's own epoch-29 law forbids as presupposing the target.")
print()
print("DONE",flush=True)
