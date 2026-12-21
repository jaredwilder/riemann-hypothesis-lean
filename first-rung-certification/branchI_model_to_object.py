"""BN190, the model-to-object gap, per SA20. Does the OBJECT force the epoch's adversary shape?
Two things the model assumed:
  (M1) a violation is a reflection-closed QUADRUPLE  -- for zeta this is FORCED by the functional
       equation plus conjugation: rho off the line => rho, conj rho, 1-rho, 1-conj rho all zeros.
  (M2) it is COUNT PRESERVING -- the model imposed this by hand. For zeta the count in [0,T] is
       N(T) = theta(T)/pi + 1 + S(T), so the count is pinned by a KNOWN smooth part up to S(T).
MEASURE how tightly: compute theta(T)/pi + 1 against the true zero count at a ladder of T, and
report S(T) directly. Truth from mpmath's zeta zeros. K811: T is the swept variable and printed.
"""
from mpmath import mp, mpf, siegeltheta, zetazero, pi, nstr
mp.dps=25
def smooth(T): return siegeltheta(T)/pi + 1
print("   M1: for zeta an off-line zero forces a reflection quadruple (functional equation +")
print("       conjugation). the MODEL's shape is the OBJECT's shape. no freedom there.")
print()
print("   M2: how tightly is the count pinned? N(T) = smooth(T) + S(T); S(T) measured directly.")
print("      T        true N(T)   smooth(T)          S(T) = N - smooth")
mx=0
for T in (10,30,50,100,200,400,800,1500):
    TT=mpf(T)
    n=0
    for j in range(1,1200):
        g=mp.im(zetazero(j))
        if g<TT: n+=1
        else: break
    s=n-smooth(TT)
    mx=max(mx,abs(s))
    print("      %-8d %-11d %-18s %s"%(T,n,nstr(smooth(TT),10),nstr(s,8)),flush=True)
print()
print("      max |S(T)| over the ladder: %s"%nstr(mx,8),flush=True)
print()
print("   READING: S(T) small means the count is pinned by a KNOWN function up to a small")
print("   correction, so count preservation is not an assumption the model imposed but a")
print("   constraint the object supplies -- to within S(T), which is the size of the gap.")
print()
print("DONE",flush=True)
