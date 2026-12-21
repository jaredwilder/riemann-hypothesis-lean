#!/usr/bin/env python3
"""Exact-rational interval certificate for a shifted Hankel Schur complement.

Given symmetric interval A (n x n), vector b, scalar c, invertible rational
P, rational q, verify uniformly:
  S = c - b^T A^{-1} b >= R(q) - ||r||^2/m > 0,
  B=P^T A P, d=P^T b, r=Bq-d, R=c-2q^Td+q^TBq,
  and B >= m I using outward rational Gershgorin inequalities.

All evidence decisions use Fraction, never floating point. This proves only
the stated interval matrix inequality if the input intervals genuinely
contain the analytical theta moments. It is not a proof of those enclosures,
not a theta rank-18 certification yet, and not a Lean proof.
"""
import argparse
import json
from fractions import Fraction as F

class Iv:
    def __init__(self,lo,hi=None):
        if isinstance(lo,float) or isinstance(hi,float):
            raise ValueError("Float input is prohibited")
        self.lo=F(str(lo));self.hi=F(str(lo if hi is None else hi))
        if self.lo>self.hi:raise ValueError("reversed interval")
    def __add__(self,y):
        y=iv(y);return Iv(self.lo+y.lo,self.hi+y.hi)
    __radd__=__add__
    def __neg__(self):return Iv(-self.hi,-self.lo)
    def __sub__(self,y):return self+-iv(y)
    def __mul__(self,y):
        y=iv(y);z=[self.lo*y.lo,self.lo*y.hi,self.hi*y.lo,self.hi*y.hi]
        return Iv(min(z),max(z))
    __rmul__=__mul__
    def maxabs(self):return max(abs(self.lo),abs(self.hi))
    def pair(self):return [str(self.lo),str(self.hi)]
def iv(x):
    if isinstance(x,Iv):return x
    if isinstance(x,(list,tuple)):
        if len(x)!=2:raise ValueError("bad interval")
        return Iv(x[0],x[1])
    return Iv(x)
def dot(a,b):
    if len(a)!=len(b):raise ValueError("bad dot")
    return sum((iv(x)*iv(y) for x,y in zip(a,b)),Iv(0))
def trans(a):return [list(x) for x in zip(*a)]
def mm(a,b):return [[dot(row,col) for col in trans(b)] for row in a]
def mv(a,b):return [dot(row,b) for row in a]
def fullrank(a):
    n=len(a);q=[[F(str(x)) for x in row] for row in a]
    for j in range(n):
        piv=next((i for i in range(j,n) if q[i][j]!=0),None)
        if piv is None:return False
        q[j],q[piv]=q[piv],q[j]
        for i in range(j+1,n):
            fac=q[i][j]/q[j][j]
            for k in range(j,n):q[i][k]-=fac*q[j][k]
    return True
def certify(data):
    a=[[iv(t) for t in row] for row in data["A"]]
    b=[iv(t) for t in data["b"]]
    c=iv(data["c"])
    p=data["P"];q=[F(str(t)) for t in data["q"]]
    n=len(a)
    if not n or len(b)!=n or len(q)!=n or len(p)!=n or any(len(r)!=n for r in a+p):
        raise ValueError("shape mismatch")
    if not fullrank(p):raise ValueError("singular rational congruence")
    if any(a[i][j].pair()!=a[j][i].pair() for i in range(n) for j in range(n)):
        raise ValueError("asymmetric input intervals")
    pi=[[iv(F(str(x))) for x in row] for row in p]
    B=mm(mm(trans(pi),a),pi);d=mv(trans(pi),b)
    for i in range(n):
        for j in range(i+1,n):
            low=max(B[i][j].lo,B[j][i].lo);high=min(B[i][j].hi,B[j][i].hi)
            if low>high:raise ValueError("inconsistent symmetry")
            B[i][j]=B[j][i]=Iv(low,high)
    m=min(B[i][i].lo-sum((B[i][j].maxabs() for j in range(n) if j!=i),F(0)) for i in range(n))
    if m<=0:
        return {"certified":False,"gershgorin_lower":str(m),"reason":"inconclusive eigenvalue bound; not nonpositivity"}
    qi=[iv(x) for x in q];Bq=mv(B,qi)
    r=[Bq[i]-d[i] for i in range(n)]
    R=c-iv(2)*dot(qi,d)+dot(qi,Bq)
    e2=sum((x.maxabs()**2 for x in r),F(0))
    lower=R.lo-e2/m
    return {"certified":lower>0,"dimension":n,"gershgorin_lower":str(m),
        "objective_interval":R.pair(),"residual_squared_upper":str(e2),
        "schur_lower":str(lower),
        "reason":"positive strict uniform Schur certificate" if lower>0 else "inconclusive; not a disproof"}
def selftest():
    t={"A":[[[4,4],[1,1]],[[1,1],[3,3]]],
       "b":[[1,1],[2,2]],"c":[3,3],
       "P":[["1","0"],["0","1"]],"q":["1/11","7/11"]}
    pos=certify(t)
    assert pos["certified"] and F(pos["schur_lower"])==F(18,11),pos
    t["c"]=[1,1]
    neg=certify(t)
    assert not neg["certified"] and F(neg["schur_lower"])==F(-4,11),neg
    t["c"]=[3,3];t["b"]=[["999/1000","1001/1000"],["1999/1000","2001/1000"]]
    interval=certify(t)
    assert interval["certified"],interval
    t["c"]=[1,3]
    uncertain=certify(t)
    assert not uncertain["certified"] and "inconclusive" in uncertain["reason"],uncertain
    t["c"]=[3,3];t["A"]=[[[1,1],[2,2]],[[2,2],[1,1]]]
    bad_conditioning=certify(t)
    assert not bad_conditioning["certified"] and bad_conditioning["gershgorin_lower"]=="-1",bad_conditioning
    t["A"]=[[[4,4],[1,1]],[[1,1],[3,3]]]
    t["P"]=[["1","0"],["0","0"]]
    try:certify(t)
    except ValueError:pass
    else:raise AssertionError("singular rational congruence accepted")
    print(json.dumps({"selftest":"PASSED","positive":pos,"negative":neg,"interval":interval,
        "uncertain":uncertain,"ill_conditioned":bad_conditioning,"singular_P":"REJECTED"},indent=2))
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input",nargs="?",help="JSON of interval A,b,c and rational P,q")
    ap.add_argument("--selftest",action="store_true")
    args=ap.parse_args()
    if args.selftest:selftest()
    if args.input:
        with open(args.input,encoding="utf-8") as file:data=json.load(file)
        print(json.dumps(certify(data),indent=2))
    if not args.selftest and not args.input:ap.print_help()
