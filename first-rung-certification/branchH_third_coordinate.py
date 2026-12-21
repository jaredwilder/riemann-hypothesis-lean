"""BN171: a THIRD coordinate -- neither the height nor the real part.
A zero of an analytic function carries more than its position: it carries the function's LOCAL
BEHAVIOUR. Candidates computable at a zero and not equal to either coordinate:
  - the multiplicity (integer)
  - the residue of zeta'/zeta there (integer = multiplicity, so same thing)
  - the value of the FUNCTIONAL EQUATION's chi factor at the zero
  - the SIGN of Z(t) just before and after, i.e. the local orientation
SCREEN each: is it a third coordinate (not a function of Im alone, not a function of Re alone),
and does it separate? BOTH arms.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero, zeta, diff, siegelz
mp.dps=20
half=mpf(1)/2
G=[mp.im(zetazero(j)) for j in range(1,6)]
ON=[mpc(half,g) for g in G]
OFF=[mpc(half+mpf('0.01'),G[0]),mpc(half-mpf('0.01'),G[0])]
def chi(z):
    # functional equation factor chi(s) = 2^s pi^(s-1) sin(pi s/2) Gamma(1-s)
    return 2**z * mp.pi**(z-1) * mp.sin(mp.pi*z/2) * mp.gamma(1-z)
def mult(z):
    return 1 if abs(diff(zeta,z))>mpf('1e-12') else 2
def orient(z):
    t=mp.im(z); e=mpf('0.01')
    return 1 if siegelz(t-e)*siegelz(t+e)<0 else 0
cands=[("multiplicity",mult),("orientation of Z",orient),("|chi| at the zero",lambda z: abs(chi(z)))]
print("   third-coordinate screen: not Im alone, not Re alone, and separating?  (BOTH arms)")
print("      candidate              on-line values          off-line values         separates?")
for nm,f in cands:
    vo=sorted({nstr(f(z),6) if not isinstance(f(z),int) else str(f(z)) for z in ON})
    vf=sorted({nstr(f(z),6) if not isinstance(f(z),int) else str(f(z)) for z in OFF})
    sep = not (set(vf) <= set(vo))
    print("      %-22s %-23s %-22s %s"%(nm,",".join(vo)[:22],",".join(vf)[:21],"YES" if sep else "no"),flush=True)
print()
print("   READING: a separating candidate that is neither coordinate would be the third one.")
print("   |chi| depends on Re AND Im, so if it separates it is a FUNCTION of Re -- check that.")
print()
print("DONE",flush=True)
