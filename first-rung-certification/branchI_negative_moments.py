"""BN196: a quantity OUTSIDE the positive-moment family. Negative moments.
Positive moments drown because the absorber grows like a high power of the height. Negative
moments invert that: sum 1/rho^k converges, and for zeta sum 1/rho is a classical CONSTANT
(1 + gamma/2 - ln(2 sqrt pi)). So the absorber does NOT grow.
The question is the signal. Measure BOTH: the signal a quadruple at height t injects into
sum 1/rho^2, and the absorber (the true value), and the ratio -- and its growth law in t.
K811: height swept and printed. Truth: absorber summed over real zeros.
"""
from mpmath import mp, mpf, mpc, zetazero, nstr, euler, log, pi, sqrt
mp.dps=25
half=mpf(1)/2
def quad(d,t):
    z=mpc(half+d,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
# absorber: sum over the first N zeros (both signs) of 1/rho^2
Z=[]
for j in range(1,801):
    g=mp.im(zetazero(j)); Z.append(mpc(half,g)); Z.append(mpc(half,-g))
A2=sum(1/z**2 for z in Z)
A1=sum(1/z for z in Z)
print("   absorber (first 800 zeros, both signs):")
print("      sum 1/rho  = %s   classical 1 + gamma/2 - ln(2 sqrt pi) = %s"
      %(nstr(mp.re(A1),12),nstr(1+euler/2-log(2*sqrt(pi)),12)),flush=True)
print("      sum 1/rho^2= %s"%nstr(mp.re(A2),12),flush=True)
print()
print("   signal injected into sum 1/rho^2 by a quadruple at (d=0.1, t), vs the absorber")
print("      t         signal                  ratio signal/absorber    growth vs previous")
prev=None
for ts in ('20','60','200','600','2000'):
    t=mpf(ts); d=mpf('0.1')
    s=abs(mp.re(sum(1/z**2 for z in quad(d,t)) - sum(1/z**2 for z in pair(t)+pair(t))))
    r=s/abs(mp.re(A2))
    g="" if prev is None else "   x%s"%nstr(s/prev,6)
    print("      %-9s %-23s %-24s%s"%(ts,nstr(s,10),nstr(r,10),g),flush=True)
    prev=s
print()
print("   READING: the absorber is a CONSTANT here, so the ratio's growth law is the signal's.")
print("   A signal that decays in t means negative moments are blind at height for the same")
print("   reason positive ones are drowned -- from the opposite direction.")
print()
print("DONE",flush=True)
