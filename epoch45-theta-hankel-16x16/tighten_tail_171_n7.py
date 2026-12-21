"""Rigorous improvement of x>=4 theta tail: pi exp(4)>171, exp(-1)<37/100 and n>=7 geometric factor 21 instead of 40.
Bounds are rational, previous enclosures are outward 1e90 fixed point; subtracting the
FLOOR of bound improvement preserves an outward upper endpoint.
"""
import json,sys
from math import comb,factorial
from fractions import Fraction as F
from rational_core import PI_LO,PI_HI,S,exp_pos_br,down,up,ceil_div
from theta_certificate_23node import tail_upper as old_tail, TERMS
assert PI_LO*exp_pos_br(F(4))[0] > 171*S*S
assert exp_pos_br(F(1))[0]*37>100*S # exp(1) > 100/37
assert exp_pos_br(F(3))[1] < 21*S
assert 2*F(22,7)**2*21**3 < 200000

def new_tail(j):
    from rational_core import exp_neg_point
    n=TERMS+1
    assert n>=7 and F(n+1,n)**4*F(3,8)**(2*n+1)<F(1,21)
    far_n=F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
    far_x=F(0)
    for n in range(1,TERMS+1):
        a=F(171*n*n)-F(9,4)
        integ=sum(F(comb(j,k)*4**(j-k)*factorial(k),1)/a**(k+1) for k in range(j+1))
        far_x += F(200000*n**4)*F(37,100)**(171*n*n)*integ
    return far_n+far_x

def tighten(data):
    out=json.loads(json.dumps(data))
    for row in out['moment_bounds']:
        old=old_tail(row['j']);new=new_tail(row['j'])
        assert old>=new,(row['j'],float(old),float(new))
        delta=down(old-new)
        hi=int(row['hi_scaled_1e90'])
        assert hi-delta>int(row['lo_scaled_1e90'])
        row['hi_scaled_1e90']=str(hi-delta)
        row['tail_upper']=float(new)
        row['tail_strategy']='pi*e^4>171; e^-1<37/100; exact rational x>=4 integral'
    out['method']=data['method']+'; tightened rigorous x>=4 theta tail'
    return out

if __name__=='__main__':
 data=json.load(open(sys.argv[1])); out=tighten(data)
 with open(sys.argv[2],'w') as f:json.dump(out,f,indent=2)
 for i in (0,20,32,40,44,48):
  print(i,float(old_tail(i)),float(new_tail(i)), 'ratio',float(old_tail(i)/new_tail(i)))
