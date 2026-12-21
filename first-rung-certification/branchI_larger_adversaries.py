"""BN187: LARGER ADVERSARIES. Q off-line quadruples against 2Q on-line pairs.
Does the admissible region stay empty when the adversary has more parameters?
Symbolic for Q=2: unknowns u1..u4, match even moments p2,p4,p6,p8. Ask whether a REAL
nonnegative solution can exist. Test by taking TWO quadruples at (d1,t1),(d2,t2) and checking
whether the reconstructed quartic in u has all-real nonnegative roots for ANY choice.
Key structural probe first: for ONE quadruple the matched roots were (t +- i d)^2. If the
Q-quadruple system's roots are just the union of each quadruple's own pair, the obstruction is
ADDITIVE and every size dies for the same reason.
"""
import sympy as sp
d1,t1,d2,t2,x=sp.symbols('d1 t1 d2 t2 x',real=True)
half=sp.Rational(1,2)
def quadpts(d,t):
    z=half+d+sp.I*t
    return [z,sp.conjugate(z),1-z,1-sp.conjugate(z)]
def pk(S,k): return sp.expand(sum(w**k for w in S))
def p_pair(u,k):
    g=sp.sqrt(u)
    return sp.expand(sp.simplify((half+sp.I*g)**k+(half-sp.I*g)**k))
print("   CONJECTURE: the Q-quadruple matching roots are the union of the per-quadruple pairs.")
print("   TEST at Q=2: do u = (t1 +- i d1)^2, (t2 +- i d2)^2 satisfy all four even moments?")
U=[(t1+sp.I*d1)**2,(t1-sp.I*d1)**2,(t2+sp.I*d2)**2,(t2-sp.I*d2)**2]
offs=quadpts(d1,t1)+quadpts(d2,t2)
allok=True
for k in (2,4,6,8):
    lhs=sp.expand(sum(p_pair(u,k) for u in U))
    rhs=sp.expand(sp.re(sp.expand(pk(offs,k))))
    diff=sp.simplify(sp.expand(lhs-rhs))
    ok=(diff==0)
    allok=allok and ok
    print("      moment p%-2d   identity holds? %s   %s"%(k,ok,"" if ok else sp.simplify(diff)),flush=True)
print()
print("      all four hold: %s"%allok,flush=True)
if allok:
    print("      => the obstruction is ADDITIVE over quadruples: the matching roots are exactly")
    print("         (t_j +- i d_j)^2, so REALITY of every root forces EVERY d_j = 0.")
    print("         The Q=1 theorem then extends to every size by the same argument.")
print()
print("DONE",flush=True)
