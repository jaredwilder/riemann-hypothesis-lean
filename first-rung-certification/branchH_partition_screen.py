"""BN169: the exit needs a set-preserving action with unbounded orbits. The zero set has none.
But the quotient escape does not actually require a GROUP ACTION -- it requires a map onto
finitely many classes on which the property is decidable. A group action is one way; an
EQUIVALENCE RELATION with finitely many classes is the general form, and it need not come from
a group.

SCREEN, both arms: does any finite partition of the zero set make the property class-decidable?
The property is 'this zero is on the line'. A partition makes it class-decidable iff no class
contains both an on-line and an off-line zero.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero
mp.dps=20
half=mpf(1)/2
G=[mp.im(zetazero(j)) for j in range(1,9)]
ON=[mpc(half,g) for g in G]
OFF=[mpc(half+mpf('0.01'),G[0]),mpc(half-mpf('0.01'),G[0])]
ALL=ON+OFF
def cls_height_band(z,k=4): return int(mp.im(z))%k
def cls_parity(z): return int(mp.floor(mp.im(z)))%2
def cls_mod_gap(z): return int(mp.im(z)/ (G[1]-G[0]))%3
def cls_re(z): return 0 if abs(mp.re(z)-half)<mpf('1e-9') else 1
parts=[("height band mod 4",cls_height_band),("parity of floor(Im)",cls_parity),
       ("height / gap mod 3",cls_mod_gap),("distance to the line",cls_re)]
print("   finite partitions: is any class PURE (no on-line and off-line together)?")
print("      partition                 #classes   mixed classes   pure?   reads Re?")
for nm,f in parts:
    d={}
    for z in ALL:
        d.setdefault(f(z),[]).append(abs(mp.re(z)-half)<mpf('1e-9'))
    mixed=sum(1 for k,v in d.items() if any(v) and not all(v))
    reads = nm=="distance to the line"
    print("      %-25s %-10d %-15d %-7s %s"%(nm,len(d),mixed,"YES" if mixed==0 else "no","YES" if reads else "no"),flush=True)
print()
print("   READING: a PURE finite partition that does NOT read Re(z) is the quotient escape.")
print("   A pure one that reads Re(z) presupposes the target, as always.")
print()
print("DONE",flush=True)
