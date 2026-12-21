"""BN168: a set-preserving action of LARGER order on the object's zeros.
The object's zeros carry one more structure the campaign has not used: they are the zeros of a
function with an EULER PRODUCT, so the primes act on the function. Does any prime-indexed map
preserve the zero set?
SCREEN, both arms, truth computed: for each candidate map, test preservation on located zeros.
"""
from mpmath import mp, mpf, mpc, nstr, zetazero, log
mp.dps=20
half=mpf(1)/2
G=[mp.im(zetazero(j)) for j in range(1,13)]
Z=[mpc(half,g) for g in G]
def inset(w,tol=mpf('1e-6')):
    return any(abs(w-y)<tol for y in Z)
cands=[("z -> z + 2pi i/log 2",      lambda z: z+mpc(0,2*mp.pi/log(2))),
       ("z -> z + i*gamma_1",        lambda z: z+mpc(0,G[0])),
       ("z -> 2z - 1/2",             lambda z: 2*z-half),
       ("z -> z + i*(g2-g1)",        lambda z: z+mpc(0,G[1]-G[0]))]
print("   set-preserving actions of larger order? (both arms: preserved count / total)")
print("      candidate                      images in the set   preserves?")
for nm,f in cands:
    k=sum(1 for z in Z if inset(f(z)))
    print("      %-30s %-19s %s"%(nm,"%d of %d"%(k,len(Z)),"YES" if k==len(Z) else "no"),flush=True)
print()
print("   CONTROL: the identity must preserve all of them")
k=sum(1 for z in Z if inset(z))
print("      identity                       %d of %d            %s"%(k,len(Z),"YES" if k==len(Z) else "FAIL"),flush=True)
print()
print("   READING: zero preserved images means the Euler-product structure gives no translation")
print("   of the zero set, which is the classical fact that the ordinates are not arithmetic.")
print()
print("DONE",flush=True)
