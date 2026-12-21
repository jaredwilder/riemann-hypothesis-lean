"""BN26: is there ANY route shape that does not inherit the marginal blindness?

The blindness comes from deciding a SIGN of a continuous quantity that vanishes at the boundary.
Escape requires a quantity that is DISCRETE at the boundary -- one that jumps rather than
crosses.  The margin-law run already showed one: the ROOT COUNT jumps (4 -> 0) exactly where
the minor crosses smoothly.

So the escape candidate is: a computation that determines the root COUNT rather than a sign.
That is exactly what Sturm sequences / the argument principle do, and crucially they are
DISCRETE: a count is an integer, and an integer computed to tolerance < 1/2 is EXACT.

SCREEN, before spending: on the verified bench, does a count-based computation stay correct
arbitrarily close to the crossing, where the sign-based one fails?
"""
from mpmath import mp, mpf, matrix, polyroots, nstr, sign
mp.dps=40
def cheb_to_mono(w):
    n=len(w)-1
    C=[[mpf(0)]*(n+1) for _ in range(n+1)]
    C[0][0]=mpf(1)
    if n>=1: C[1][1]=mpf(1)
    for k in range(2,n+1):
        for i in range(k+1):
            C[k][i]=(2*C[k-1][i-1] if i>=1 else mpf(0))-C[k-2][i]
    co=[mpf(0)]*(n+1)
    for p in range(n+1):
        for i in range(n+1): co[i]+=w[p]*C[p][i]
    return co
def sturm_count(co,a,b):
    # number of distinct real roots of P in (a,b] by Sturm's theorem
    P=[co[i] for i in range(len(co))]
    def deriv(p): return [i*p[i] for i in range(1,len(p))]
    def polyval(p,x):
        s=mpf(0)
        for i in range(len(p)-1,-1,-1): s=s*x+p[i]
        return s
    def polydivrem(p,q):
        p=p[:]; dq=len(q)-1
        while len(p)-1>=dq and any(c!=0 for c in p):
            d=len(p)-1-dq; c=p[-1]/q[-1]
            for i in range(len(q)): p[d+i]-=c*q[i]
            while len(p)>1 and p[-1]==0: p.pop()
            if len(p)-1<dq: break
        return p
    seq=[P,deriv(P)]
    while len(seq[-1])>1:
        r=polydivrem(seq[-2],seq[-1])
        r=[-c for c in r]
        if all(c==0 for c in r): break
        seq.append(r)
    def V(x):
        s=[polyval(p,x) for p in seq]
        s=[v for v in s if v!=0]
        return sum(1 for i in range(len(s)-1) if sign(s[i])!=sign(s[i+1]))
    return V(a)-V(b)
print("      t          true real roots   Sturm count in (-1,1]   min Hermite minor   sign usable?")
for t in (mpf('0.9'),mpf('0.999'),mpf('0.99999'),mpf('0.9999999'),mpf('1.0000001'),mpf('1.00001'),mpf('1.001')):
    w=[t,mpf(0),mpf(0),mpf(0),mpf(1)]
    co=cheb_to_mono(w); n=len(co)-1
    poly=[co[n-i] for i in range(n+1)]
    rts=polyroots(poly,maxsteps=400,extraprec=400)
    nreal=sum(1 for r in rts if abs(mp.im(r))<mpf(10)**-25 and -1<=mp.re(r)<=1)
    sc=sturm_count(co,mpf(-1),mpf(1))
    p=[sum(r**k for r in rts) for k in range(2*n)]
    ms=[]
    for k in range(1,n+1):
        M=matrix(k,k)
        for i in range(k):
            for j in range(k): M[i,j]=p[i+j]
        ms.append(mp.re(mp.det(M)))
    mm=min(ms)
    print("      %-10s %2d                %2d                      %-19s %s"
          %(nstr(t,8),nreal,sc,nstr(mm,8),"no, |minor| tiny" if abs(mm)<mpf('1e-5') else "yes"),flush=True)
print()
print("   READING: if the Sturm count stays EXACT where the minor's sign is unusable, the count")
print("   route ESCAPES the marginal blindness -- an integer needs only tolerance < 1/2.")
print()
print("DONE",flush=True)
