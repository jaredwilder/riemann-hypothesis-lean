"""K412's discharge condition: is the challenge a truncation artifact?

Rerun with the confound removed:
  - window widened to N=13
  - contiguous positivity demanded at EVERY depth the window allows (r up to 6)
  - the negative minor's rows AND columns restricted to indices <= N-4, away from the edge
"""
import random, itertools
from fractions import Fraction as F
N=13; EDGE=N-4
def det(M):
    n=len(M)
    if n==0: return F(1)
    M=[r[:] for r in M]; d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]; inv=F(1)/M[c][c]
        for r in range(c+1,n):
            f=M[r][c]*inv
            if f:
                for cc in range(c,n): M[r][cc]-=f*M[c][cc]
    return d
def build(bs):
    a=[F(1)]+[F(0)]*(N-1)
    for b in bs:
        a=[a[n]+(b*a[n-1] if n>=1 else F(0)) for n in range(N)]
    return a
def contiguous_ok(a,R=6):
    for r in range(1,R+1):
        for k in range(0,N-r):
            M=[[ (a[k+j-i] if 0<=k+j-i<N else F(0)) for j in range(r)] for i in range(r)]
            if det(M)<=0: return False
    return True
def Tm(a,rows,cols):
    return [[ (a[c-r] if 0<=c-r<N else F(0)) for c in cols] for r in rows]
def neg_minor_interior(a,maxsz=4):
    idx=range(0,EDGE+1)
    for sz in range(2,maxsz+1):
        for rows in itertools.combinations(idx,sz):
            for cols in itertools.combinations(idx,sz):
                if list(rows)==list(range(rows[0],rows[0]+sz)) and list(cols)==list(range(cols[0],cols[0]+sz)):
                    continue
                if det(Tm(a,rows,cols))<0: return (rows,cols)
    return None
random.seed(23)
q=0; hits=[]; tried=0
for _ in range(1500):
    bs=[F(random.randint(1,30),random.randint(1,10)) for _ in range(random.randint(4,12))]
    a=build(bs)
    if random.random()<0.75:
        i=random.randint(1,N-1); a=a[:]; a[i]=a[i]*F(random.randint(85,120),100)
    tried+=1
    if not contiguous_ok(a): continue
    q+=1
    h=neg_minor_interior(a)
    if h: hits.append((a,h))
    if len(hits)>=3: break
print("   window N=%d, interior indices 0..%d, contiguous depth 6"%(N,EDGE),flush=True)
print("   tried %d, qualifying %d, interior negative minors %d"%(tried,q,len(hits)),flush=True)
for a,h in hits[:3]:
    print("      rows=%s cols=%s"%h,flush=True)
    print("      a=%s"%[str(x) for x in a[:6]],flush=True)
print()
if q==0: print("   VACUOUS again: nothing qualified at depth 6.")
elif not hits: print("   NO interior counterexample among %d qualifying sequences:"%q); print("   the earlier challenge is consistent with being a TRUNCATION ARTIFACT.")
else: print("   the challenge SURVIVES the confound: strict contiguous positivity does not imply total positivity.")
print()
print("DONE",flush=True)
