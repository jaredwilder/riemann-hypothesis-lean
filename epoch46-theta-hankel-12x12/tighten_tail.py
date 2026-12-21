#!/usr/bin/env python3
"""Exact rational tightening of the x>=4 theta-series tail of an existing outward interval."""
import json,sys
from fractions import Fraction as F
from math import comb,factorial
from rational_core import PI_LO,S,exp_pos_br,down,exp_neg_point
from theta_certificate_17node import tail_upper as old_tail, TERMS
# Rational facts used to upgrade the analytic envelope:
assert PI_LO*exp_pos_br(F(4))[0] > 170*S*S
assert exp_pos_br(F(1))[0]*37 > 100*S
assert exp_pos_br(F(3))[1] < 21*S
assert 2*F(22,7)**2*21**3 < 200000

def new_tail(j):
    n=TERMS+1
    far_n=F(40*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
    far_x=F(0)
    for n in range(1,TERMS+1):
        a=F(170*n*n)-F(9,4)
        integ=sum(F(comb(j,k)*4**(j-k)*factorial(k),1)/a**(k+1) for k in range(j+1))
        far_x+=F(200000*n**4)*F(37,100)**(170*n*n)*integ
    return far_n+far_x

def tighten(data):
    out=json.loads(json.dumps(data))
    for row in out['moment_bounds']:
        old=old_tail(row['j']);new=new_tail(row['j'])
        assert old>=new
        delta=down(old-new) # subtract only floor, preserve upper enclosure
        hi=int(row['hi_scaled_1e90'])
        assert hi-delta>int(row['lo_scaled_1e90'])
        row['hi_scaled_1e90']=str(hi-delta)
        row['tail_upper']=float(new)
        row['tail_strategy']='pi*e^4>170; e^-1<37/100; rigorous rational x>=4 integral'
    out['method']=data['method']+'; tighter analytic x>=4 tail'
    return out

if __name__=='__main__':
    data=json.load(open(sys.argv[1]))
    with open(sys.argv[2],'w') as f:json.dump(tighten(data),f,indent=2)
    print('RATIONAL_TAIL_TIGHTENING_PASS')
