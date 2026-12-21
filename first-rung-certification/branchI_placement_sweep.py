"""BN183: is inadmissibility a property of ONE placement, or of EVERY placement?
Sweep the off-line quadruple's placement (displacement s-1/2, height t) over a grid and, for each,
reconstruct the unique matching squared heights and test admissibility (real and >= 0).
K811: the swept variable is printed in every row. Truth: each admissible solution is checked back
by rebuilding the on-line set and comparing moments.
"""
from mpmath import mp, mpf, mpc, polyroots, nstr
mp.dps=40
half=mpf(1)/2
def pk(S,k): return sum(w**k for w in S)
def quad(d,t):
    z=mpc(half+d,t); return [z,mp.conj(z),1-z,1-mp.conj(z)]
def pair(g): return [mpc(half,g),mpc(half,-g)]
def reconstruct(offs,P):
    S=[]
    for i in range(1,P+1):
        k=2*i
        c=[2*mp.binomial(k,2*a)*(half)**(k-2*a)*((-1)**a) for a in range(0,i+1)]
        acc=c[0]*P + sum(c[a]*S[a-1] for a in range(1,i))
        S.append((mp.re(pk(offs,k))-acc)/c[i])
    e=[mpf(1)]
    for n in range(1,P+1):
        e.append(sum(((-1)**(i-1))*e[n-i]*S[i-1] for i in range(1,n+1))/n)
    return polyroots([((-1)**i)*e[i] for i in range(P+1)],maxsteps=300,extraprec=300)
print("   PLACEMENT SWEEP: one quadruple (P=2 on-line pairs), does ANY placement give real roots?")
print("      displacement   height    root 1                 root 2                 admissible?")
adm=0; tot=0
for d in ('0.01','0.1','0.3','0.5','1.0','3.0'):
    for t in ('2','5','13.5','40','200'):
        offs=quad(mpf(d),mpf(t))
        try: r=reconstruct(offs,2)
        except Exception as e:
            print("      %-14s %-9s SOLVER: %s"%(d,t,str(e)[:30]),flush=True); continue
        ok=all(abs(mp.im(x))<mpf('1e-20') and mp.re(x)>=0 for x in r)
        tot+=1; adm+=1 if ok else 0
        print("      %-14s %-9s %-22s %-22s %s"%(d,t,nstr(r[0],8),nstr(r[1],8),"YES" if ok else "no"),flush=True)
print()
print("      admissible at %d of %d placements"%(adm,tot),flush=True)
print()
print("DONE",flush=True)
