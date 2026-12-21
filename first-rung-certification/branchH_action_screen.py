"""BN166: the shared exit needs a group action on the zero set with finitely many orbits.
SCREEN candidate actions -- both arms: (a) does it preserve the zero set, (b) how many orbits?
The object supplies exactly one natural action: the functional equation's involution.
An involution has orbits of size at most 2 -- so infinitely many orbits. Test that and look for
any action with a finite orbit count.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero
mp.dps=20
half=mpf(1)/2
G=[mp.im(zetazero(j)) for j in range(1,9)]
Z=[mpc(half,g) for g in G]+[mpc(half,-g) for g in G]
def involution(z): return 1-mp.conj(z)
def conj(z): return mp.conj(z)
def shift(z): return mpc(mp.re(z), mp.im(z)+ (G[1]-G[0]))
def scale(z): return mpc(mp.re(z), mp.im(z)*2)
acts=[("functional involution",involution),("complex conjugation",conj),
      ("shift by a gap",shift),("scale the height",scale)]
def preserves(f,Zs,tol=mpf('1e-6')):
    for z in Zs:
        w=f(z)
        if not any(abs(w-y)<tol for y in Zs): return False
    return True
print("   candidate actions on the zero set; BOTH arms (preserves? orbit count?)")
print("      action                    preserves the set?   orbit size   #orbits on %d zeros"%len(Z))
for nm,f in acts:
    p=preserves(f,Z)
    # orbit sizes under repeated application
    seen=set(); sizes=[]
    for z in Z:
        key=nstr(z,10)
        if key in seen: continue
        o=[z]; w=f(z); guard=0
        while not any(abs(w-y)<mpf('1e-6') for y in o) and guard<8:
            o.append(w); w=f(w); guard+=1
        for y in o: seen.add(nstr(y,10))
        sizes.append(len(o))
    print("      %-25s %-20s %-12s %d"%(nm,"YES" if p else "no",max(sizes) if sizes else 0,len(sizes)),flush=True)
print()
print("   READING: an action with FINITELY many orbits on an infinite set needs unbounded orbits.")
print("   An involution's orbits have size <= 2, so it gives infinitely many.")
print()
print("DONE",flush=True)
