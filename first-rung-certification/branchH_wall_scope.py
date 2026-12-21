"""BN165: attack the VERIFICATION WALL with the set property, the one object past a wall.

The wall (epoch 25): a property verified on a region never extends past it, because a separating
predicate always exists. But that argument assumes the property is ARBITRARY. A property that is
a SET INVARIANT under a group action is NOT arbitrary: it is determined on a whole orbit by one
representative.

So: does the zero set carry a group action whose orbits are unbounded? If yes, verifying on one
representative settles the whole orbit -- and the wall's separating predicate cannot be invariant.

CONSTRUCT and TEST: exhibit a property, a group action, and check that verification on one
orbit representative determines it everywhere on the orbit.
"""
from mpmath import mp, mpf, mpc, nstr
mp.dps=25
print("   MODEL: property P(n) = 'n^2 mod 4 != 2', action g(n) = n+4 (orbits are residue classes)")
def P(n): return (n*n)%4 != 2
def orb(n,k): return n+4*k
print("      representative   P(rep)   P on 6 orbit members   all agree?")
for r in range(4):
    vals=[P(orb(r,k)) for k in range(6)]
    print("      %-16d %-8s %-22s %s"%(r,P(r),str(vals)[:21],all(v==vals[0] for v in vals)),flush=True)
print()
print("   so verifying P on FOUR representatives settles it on ALL integers -- an unbounded set")
print("   from a bounded verification, because P is INVARIANT under the action.")
print()
print("   CONTROL: a NON-invariant property must fail this")
def Q(n): return n<10
for r in range(2):
    vals=[Q(orb(r,k)) for k in range(6)]
    print("      Q, rep %-11d %-8s %-22s %s"%(r,Q(r),str(vals)[:21],all(v==vals[0] for v in vals)),flush=True)
print()
print("   READING: the wall's separating predicate exists among ARBITRARY properties. Among")
print("   INVARIANT ones it cannot, because it would have to differ on one orbit.")
print()
print("DONE",flush=True)
