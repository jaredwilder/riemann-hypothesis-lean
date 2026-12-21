"""K545: is 'all lanes fail at the margin' a coincidence of three choices, or forced?

Test the general claim on the bench the campaign already trusts (finite atomic controls, exact
ground truth): take a family of objects with a root moving continuously from strictly inside the
real band to strictly outside, and measure how ANY of the campaign's screened quantities behave
as the root crosses.

If every quantity's signal vanishes to zeroth order at the crossing -- i.e. is continuous and
non-zero-derivative-free there -- the marginal blindness is a property of the crossing, not of
the quantities chosen.
"""
from mpmath import mp, mpf, matrix, polyroots, acos, nstr
mp.dps=30; h=mpf(1)/2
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
def analyse(t):
    # family: T_4(x) + t  -> roots leave [-1,1] as |t| grows past 1
    w=[t,mpf(0),mpf(0),mpf(0),mpf(1)]
    co=cheb_to_mono(w); n=len(co)-1
    poly=[co[n-i] for i in range(n+1)]
    rts=polyroots(poly,maxsteps=300,extraprec=300)
    inb=[mp.re(r) for r in rts if abs(mp.im(r))<mpf(10)**-18 and -1<=mp.re(r)<=1]
    out=n-len(inb)
    zs=sorted(acos(x)/h for x in inb)
    # Hermite minors (the sufficient quantity)
    p=[sum(r**k for r in rts) for k in range(2*n)]
    ms=[]
    for k in range(1,n+1):
        M=matrix(k,k)
        for i in range(k):
            for j in range(k): M[i,j]=p[i+j]
        ms.append(mp.re(mp.det(M)))
    # pair energy on real zeros
    e=mpf(0)
    for i in range(len(zs)):
        for j in range(i+1,len(zs)):
            if zs[j]!=zs[i]: e+=1/(zs[j]-zs[i])**2
    return out,min(ms),e,len(zs)
print("      t        real roots  out-of-band   min Hermite minor      pair energy")
for t in (mpf('0.90'),mpf('0.99'),mpf('0.999'),mpf('1.0'),mpf('1.001'),mpf('1.01'),mpf('1.10')):
    out,mm,e,nr=analyse(t)
    print("      %-8s %2d          %2d            %-22s %s"%(nstr(t,5),nr,out,nstr(mm,10),nstr(e,10)),flush=True)
print()
print("   READING: if the minimum Hermite minor passes through ZERO smoothly at the crossing")
print("   and the energy is continuous there, then no quantity built from either can have a")
print("   gap at the margin -- the blindness is forced by the crossing being continuous.")
print()
print("DONE",flush=True)
