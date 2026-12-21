"""Exact-rational extension of the certified 0..4 quadrature to 0..4.1.

Input is the *untightened* 23-node rank-17 raw 0..4 certificate.
No floating point used in accepting any inequality.
"""
from fractions import Fraction as F
from math import factorial,comb
from rational_core import S, PI_LO,PI_HI,exp_pos_br,exp_neg_point,down,up
from theta_certificate_23node_moment72 import tail_upper as old_tail
import theta_certificate_23node_X5_moment72 as ext
import json,sys,time
X=F(41,10)
A=189

def new_tail(j):
    """Envelope of n<=6 terms for x>=X; omitted n>=7 on all [0,infinity).

    Since pi*e^X > 189, for x=X+t, e^t >= 1+t:
    2*pi^2*n^4*e^(9x/4)*exp(-pi*n^2*exp(x))
    < (20*15000)*n^4*exp(-189*n^2)*exp(-(189*n^2-9/4)*t).
    Bounds pi² and exp(9X/4) are exact rational checks.
    """
    assert PI_LO*exp_pos_br(X)[0] > A*S*S
    assert 2*PI_HI*PI_HI < 20*S*S
    assert exp_pos_br(F(369,80))[1] < 110*S
    assert 110**2 < 15000
    n=7
    assert F(n+1,n)**4 * F(3,8)**(2*n+1) < F(1,21)
    omitted=F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
    rest=F(0)
    for n in range(1,7):
        rate=F(A*n*n)-F(9,4)
        integ=sum(F(comb(j,k))*X**(j-k)*factorial(k)/rate**(k+1) for k in range(j+1))
        rest+=F(300000*n**4)*F(exp_neg_point(A*n*n*S,False),S)*integ
    return omitted+rest

def extend(raw_path,output_path,cells=48):
    data=json.load(open(raw_path));assert data['rank']==18 and data['n_terms']==6
    ext.JMAX=72;ext.TERMS=6
    part=ext.compute_segment(F(4),X,cells)
    output=json.loads(json.dumps(data))
    for ki,row in enumerate(output['moment_bounds']):
        j=row['j'];old=old_tail(j);new=new_tail(j)
        lo=int(row['lo_scaled_1e90'])+down(part['clo'][ki]-part['err'][ki])
        hi=int(row['hi_scaled_1e90'])-down(old)+up(part['chi'][ki]+part['err'][ki]+new)
        assert 0<lo<=hi
        row['lo_scaled_1e90']=str(lo);row['hi_scaled_1e90']=str(hi)
        row['quadrature_error_extension']=float(part['err'][ki]);row['tail_upper']=float(new)
        row['tail_strategy']='integral[0,4]+exact 23-node integral[4,41/10] + analytic x>=41/10 tail'
    output['N']=data['N']+cells
    output['method']=data['method']+'; X=41/10 exact-rational extension and analytic tail'
    output['segments'].append({'left':'4','right':'41/10','cells':cells})
    with open(output_path,'w') as f:json.dump(output,f,indent=2)
    print('EXTENDED_RANK17_X41_10',len(output['moment_bounds']),'moments','tail_j68',float(new_tail(68)),'segment_err_j68',float(part['err'][-1]))
    return output
if __name__=='__main__':
 extend(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 48)
