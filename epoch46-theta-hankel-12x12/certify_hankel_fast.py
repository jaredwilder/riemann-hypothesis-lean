#!/usr/bin/env python3
"""Exact fixed-point interval LDL proof for theta Hankel matrices, arbitrary tested rank ≤ 12.
Proof decisions: integer arithmetic only. Outward rounding after every operation.
"""
from fractions import Fraction as F
from math import factorial
import json,argparse,time
P=10**240
M=10**90

def flo(a,b):
    assert b>0
    return a//b
def cei(a,b):
    assert b>0
    return -(-a//b)
def tofix(x):return (flo(x[0].numerator*P,x[0].denominator),cei(x[1].numerator*P,x[1].denominator))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def sub(x,y):return (x[0]-y[1],x[1]-y[0])
def mul(x,y):
    products=[a*b for a in x for b in y]
    return (flo(min(products),P),cei(max(products),P))
def div(x,y):
    assert y[0]>0 or y[1]<0,('division by interval containing zero',y)
    rat=[]
    for a in x:
        for b in y:
            if b<0:a,b=-a,-b
            rat.append((flo(a*P,b),cei(a*P,b)))
    return min(v[0] for v in rat),max(v[1] for v in rat)
def scale(x,v):
    assert isinstance(v,F)
    if v>=0:return flo(x[0]*v.numerator,v.denominator),cei(x[1]*v.numerator,v.denominator)
    return scale((-x[1],-x[0]),-v)
def coefficient_intervals(rows):
    n=len(rows)
    assert n>=7 and n%2==1
    I=[]
    for k,row in enumerate(rows):
        assert row['j']==2*k
        lo=int(row.get('lo_scaled_1e90',row.get('lo_scaled_1e50')));hi=int(row.get('hi_scaled_1e90',row.get('hi_scaled_1e50')))
        assert 0<lo<=hi
        I.append(tofix((F(lo,M),F(hi,M))))
    mm=[scale(I[k],F(1,4**(2*k+1))) for k in range(n)]
    aa=[(P,P)]+[div(mm[k],scale(mm[0],F(factorial(2*k)))) for k in range(1,n)]
    gg=[]
    for t in range(n-1):
        v=scale(aa[t+1],F(2*(t+1)))
        for k in range(1,t+1):v=sub(v,mul(aa[k],gg[t-k]))
        gg.append(v)
    return [scale(gg[i],F((-1)**i)) for i in range(n-1)]

def ldl(H):
    n=len(H);L=[[(P,P) if i==j else (0,0) for j in range(n)] for i in range(n)]
    piv=[]
    for k in range(n):
        d=H[k][k]
        for j in range(k):d=sub(d,mul(mul(L[k][j],L[k][j]),piv[j]))
        if d[0]<=0:return {'certified':False,'failed_pivot':k,'lower':d[0],'upper':d[1]}
        piv.append(d)
        for i in range(k+1,n):
            t=H[i][k]
            for j in range(k):t=sub(t,mul(mul(L[i][j],L[k][j]),piv[j]))
            L[i][k]=div(t,piv[k])
    det=(P,P)
    for d in piv:det=mul(det,d)
    # The fixed-point product can underflow to zero for very small determinants.
    # Compute the decimal exponent of the exact rational product of pivot lowers.
    exact=F(1)
    for d in piv:exact*=F(d[0],P)
    num,den=exact.numerator,exact.denominator
    exponent=len(str(num))-len(str(den))
    if exponent>=0:
        if num<den*10**exponent:exponent-=1
    elif num*10**(-exponent)<den:exponent-=1
    return {'certified':True,'pivot_lowers':[x[0] for x in piv],
            'det_lower':det[0],'det_upper':det[1],
            'exact_det_lower_floor_log10':exponent}

def verify(data):
    mu=coefficient_intervals(data['moment_bounds']);size=(len(mu)+1)//2
    checks={}
    for shift in (0,1):
        for n in range(1,size+1):
            H=[[mu[i+j+shift] for j in range(n)] for i in range(n)]
            checks[f'{n}x{n}_shift{shift}']=ldl(H)
    return {'method':data['method'],'N':data['N'],'scale':str(P),'checks':checks,'all_certified':all(x['certified'] for x in checks.values())}

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('moments');p.add_argument('--output',default='hankel_fast.json');args=p.parse_args()
    st=time.monotonic()
    r=verify(json.load(open(args.moments)))
    with open(args.output,'w') as f:json.dump(r,f,indent=2)
    for name,v in r['checks'].items():
        print(name,'CERTIFIED' if v['certified'] else 'INCONCLUSIVE',
              'exact determinant lower log10 floor',v.get('exact_det_lower_floor_log10','n/a'),
              'fixed-point underflow possible')
    print('elapsed',round(time.monotonic()-st,3))
    if not r['all_certified']:raise SystemExit('INCONCLUSIVE')
