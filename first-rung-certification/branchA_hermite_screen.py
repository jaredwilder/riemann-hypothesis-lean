"""SC20's remedy: power sums by DIRECT SUMMATION over the exactly known roots.
No recursion.  Calibrate on cases the theorem decides BEFORE anything else (K517).
"""
from mpmath import mp, mpf, matrix, polyroots, nstr
import random
mp.dps=30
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
def minors_from_roots(rts):
    n=len(rts)
    p=[sum(r**k for r in rts) for k in range(2*n)]
    ms=[]
    for k in range(1,n+1):
        M=matrix(k,k)
        for i in range(k):
            for j in range(k): M[i,j]=p[i+j]
        ms.append(mp.det(M))
    return ms
print("   CALIBRATION on cases the theorem decides (K517)")
for name,rts in (("all real: 1,2,3",[mpf(1),mpf(2),mpf(3)]),
                 ("all real: -1,0,1,4",[mpf(-1),mpf(0),mpf(1),mpf(4)]),
                 ("complex pair: 1, i, -i",[mpf(1),mp.mpc(0,1),mp.mpc(0,-1)])):
    ms=minors_from_roots(rts)
    npos=sum(1 for m in ms if mp.re(m)>0)
    print("      %-22s minors %s   all positive: %s"
          %(name,", ".join(nstr(mp.re(m),7) for m in ms),"YES" if npos==len(rts) else "no"),flush=True)
print()
random.seed(9); rows=[]
for _ in range(80):
    n=random.randint(3,6)
    w=[mpf(random.randint(-6,6)) for _ in range(n+1)]
    if w[-1]==0: w[-1]=mpf(1)
    co=cheb_to_mono(w); nn=len(co)-1
    if co[nn]==0: continue
    poly=[co[nn-i] for i in range(nn+1)]
    rts=polyroots(poly,maxsteps=300,extraprec=300)
    nreal=sum(1 for r in rts if abs(mp.im(r))<mpf(10)**-18)
    ms=minors_from_roots(rts)
    npos=sum(1 for m in ms if mp.re(m)>0)
    rows.append((nn,nreal,npos))
    if len(rows)>=24: break
ar=[r for r in rows if r[1]==r[0]]; cx=[r for r in rows if r[1]<r[0]]
print("   %d all-real controls, %d with complex roots"%(len(ar),len(cx)),flush=True)
sep = all(r[2]==r[0] for r in ar) and all(r[2]<r[0] for r in cx)
print("   all minors positive exactly on the all-real controls: %s"%sep,flush=True)
pairs=sorted(set((r[1],r[2]) for r in cx))
print("   (real roots, positive minors) among complex cases: %s"%pairs,flush=True)
graded = len(set(p[1] for p in pairs))>1
exact = all(a==b for a,b in pairs)
print("   sign count GRADED: %s     equals the real-root count exactly: %s"%(graded,exact),flush=True)
print()
print("DONE",flush=True)
