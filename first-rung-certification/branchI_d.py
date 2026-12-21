"""The numeric solver found nothing. Do it ALGEBRAICALLY instead -- no solver.
A pair at height g contributes to moment k:  (1/2+ig)^k + (1/2-ig)^k.
Write w = -g^2. Then the pair's generating data is determined by w, and the even-moment system
in P unknowns w_1..w_P is a POWER-SUM system: matching P moments determines the elementary
symmetric functions of the w_j uniquely (Newton's identities), hence the polynomial whose roots
they are. The adversary is REALIZABLE exactly when every root is real and <= 0 (so g is real).
So the question is not solvability -- it is whether the roots land in the admissible orthant.
Truth: the reconstructed polynomial's roots are printed and checked back against the targets.
"""
from mpmath import mp, mpf, mpc, polyroots, nstr
mp.dps=40
half=mpf(1)/2
def pk(S,k): return sum(w**k for w in S)
def quad(s,t):
    z=mpc(s,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
# a pair's moment k depends on g only through g^2; define m_k(u) with u=g^2
def mk(u,k):
    g=mp.sqrt(mpc(u,0))
    return (half+1j*g)**k + (half-1j*g)**k
print("   ALGEBRAIC route: match moments 1..P by reconstructing the polynomial in u = g^2")
print("      Q   P    roots u_j real & >=0 ?   first separating order")
for Q in (1,2,3):
    offs=[]
    for j in range(Q): offs+=quad(half+mpf('0.3'),mpf(13)+2*j)
    P=2*Q
    # unknown u_1..u_P. moments: sum_j mk(u_j,k) = target_k, k=1..P  (k=0 automatic)
    # mk is a polynomial in u of degree floor(k/2); the system is triangular in the power sums
    # of u only for even k. Use even k = 2,4,...,2P and solve the induced power-sum system in u.
    # m_{2i}(u) = sum over binomials; leading term in u is 2*(-1)^i u^i. Build targets for s_i = sum u_j^i
    S=[]
    ok=True
    for i in range(1,P+1):
        k=2*i
        tgt=pk(offs,k)
        # subtract the contributions of lower powers of u using already-known S
        # m_k(u) = sum_{a=0}^{i} C(k,2a) (1/2)^(k-2a) (i)^(2a) u^a ... compute symbolically by sampling
        # sample-free: m_k(u) = sum_{a} c_a u^a with c_a = 2*C(k,2a)*(1/2)^(k-2a)*(-1)^a
        c=[2*mp.binomial(k,2*a)*(half)**(k-2*a)*((-1)**a) for a in range(0,i+1)]
        # sum_j m_k(u_j) = sum_a c_a S_a,  S_0 = P
        acc=c[0]*P + sum(c[a]*S[a-1] for a in range(1,i))
        Si=(mp.re(tgt)-acc)/c[i]
        S.append(Si)
    # Newton -> elementary symmetric e_1..e_P
    e=[mpf(1)]
    for n in range(1,P+1):
        tot=mpf(0)
        for i in range(1,n+1):
            tot+= ((-1)**(i-1))*e[n-i]*S[i-1]
        e.append(tot/n)
    coeffs=[((-1)**i)*e[i] for i in range(P+1)]
    rts=polyroots(coeffs,maxsteps=200,extraprec=200)
    admiss=all(abs(mp.im(r))<mpf('1e-20') and mp.re(r)>=0 for r in rts)
    if admiss:
        on=[]
        for r in rts: on+=pair(mp.sqrt(mp.re(r)))
        fs=None
        for k in range(0,2*P+6):
            if abs(pk(on,k)-pk(offs,k))>mpf('1e-12') and fs is None: fs=k
        print("      %-3d %-4d %-23s %s"%(Q,P,"YES admissible",fs),flush=True)
    else:
        bad=[nstr(r,6) for r in rts if not(abs(mp.im(r))<mpf('1e-20') and mp.re(r)>=0)][:3]
        print("      %-3d %-4d %-23s %s"%(Q,P,"NO -- "+",".join(bad),"adversary NOT REALIZABLE"),flush=True)
print()
print("DONE",flush=True)
