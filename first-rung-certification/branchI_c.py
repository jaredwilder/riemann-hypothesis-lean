"""BN181: the parameter count against the order count.
An adversary: Q off-line quadruples (each 2 real params s,t) replacing P on-line pairs (each 1
real param g), with 4Q = 2P so P = 2Q.
  free params of the adversary = 2Q (off-line) + 2Q (on-line heights) = 4Q
  but reflection symmetry makes ODD moments come free once the even below is bought (measured
  last round), so the instrument's INDEPENDENT constraints are the EVEN orders 0,2,4,...
  matching even orders 0..2m costs m+1 equations.
MEASURE: solve numerically for the largest number of even orders an adversary of size Q can
match, and see whether it grows faster than Q. Truth = residual printed per order.
"""
from mpmath import mp, mpf, mpc, findroot, nstr
mp.dps=40
half=mpf(1)/2
def pk(S,k): return sum(w**k for w in S)
def quad(s,t):
    z=mpc(s,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
print("   adversary size Q quadruples vs 2Q on-line pairs; how many EVEN orders can it match?")
print("      Q   free params   even orders matched   first separating order")
for Q in (1,2,3):
    # off-line: fix the quadruples (the violation we want to hide), solve on-line heights
    offs=[]
    for j in range(Q):
        offs+=quad(half+mpf('0.3'),mpf(13)+j*2)
    P=2*Q
    # solve for P heights matching even orders 0,2,...,2(P-1)? p0 automatic (4Q=2*2Q ok)
    # unknowns P heights -> can match P equations; p0 free, so even orders 2,4,...,2P
    def F(*gs):
        on=[]
        for g in gs: on+=pair(g)
        return [mp.re(pk(on,2*i)-pk(offs,2*i)) for i in range(1,P+1)]
    try:
        g0=[mpf(13)+j for j in range(P)]
        sol=findroot(F,g0,tol=mpf('1e-30'),maxsteps=200)
        gs=[sol[i] for i in range(P)] if P>1 else [sol]
        on=[]
        for g in gs: on+=pair(g)
        matched=0; firstsep=None
        for k in range(0,2*P+4):
            d=abs(pk(on,k)-pk(offs,k))
            if d<mpf('1e-15'): matched+=1
            elif firstsep is None: firstsep=k
        ev=sum(1 for i in range(0,P+2) if abs(pk(on,2*i)-pk(offs,2*i))<mpf('1e-15'))
        print("      %-3d %-13d %-21d %s"%(Q,4*Q,ev,firstsep),flush=True)
    except Exception as e:
        print("      %-3d %-13d SOLVER FAILED: %s"%(Q,4*Q,str(e)[:40]),flush=True)
print()
print("   READING: if the first separating order grows LINEARLY in Q, the adversary keeps pace")
print("   and no fixed moment order suffices; if it saturates, a fixed order kills every size.")
print()
print("DONE",flush=True)
