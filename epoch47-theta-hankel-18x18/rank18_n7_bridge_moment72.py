"""Constructive rank-17 moment correction: integrate n=7 exactly over [0,1/4],
then use explicit rational exponential tail for n=7 after 1/4 and global n>=8.
Input: certified n1..6 moments through x=41/10 (X41 bridge).
"""
from fractions import Fraction as F
from math import factorial,comb
from rational_core import S,PI_LO,PI_HI,exp_pos_br,exp_neg_point,down,up
import theta_certificate_23node_n7_moment72 as quad
import json,sys
X=F(1,4);N=7

def old_n7plus_global(j):
 n=N
 assert F(n+1,n)**4*F(3,8)**(2*n+1) < F(1,21)
 return F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)

def new_n7_after_quarter_and_n8plus(j):
 """Bounds integrals of each nonnegative theta summand for x>=1/4 and n>=8 globally.
 Because π*7²*e^(1/4)>197, exp(t)>=1+t,
 K_7(x)<=40*7⁴*exp(-197)*exp(-(197-9/4)t) for x=1/4+t.
 n>=8 global series bound uses geometric ratio <1/21.
 """
 assert PI_LO*49*exp_pos_br(X)[0] > 197*S*S
 assert 2*PI_HI*PI_HI < 20*S*S
 assert exp_pos_br(F(9,16))[1] < 2*S
 n=8
 assert F(n+1,n)**4*F(3,8)**(2*n+1)<F(1,21)
 plus8=F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
 r=F(197)-F(9,4)
 integral=sum(F(comb(j,k))*X**(j-k)*factorial(k)/r**(k+1) for k in range(j+1))
 tail7=F(40*7**4)*F(exp_neg_point(197*S,False),S)*integral
 return tail7+plus8

def correct(input_path,output_path,cells=100):
 data=json.load(open(input_path));assert data['rank']==18 and data['n_terms']==6
 quad.JMAX=72;quad.TERMS=7
 piece=quad.compute_segment(F(0),X,cells)
 result=json.loads(json.dumps(data))
 for ki,row in enumerate(result['moment_bounds']):
  j=row['j'];old=old_n7plus_global(j);new=new_n7_after_quarter_and_n8plus(j)
  lo=int(row['lo_scaled_1e90'])+down(piece['clo'][ki]-piece['err'][ki])
  hi=int(row['hi_scaled_1e90'])-down(old)+up(piece['chi'][ki]+piece['err'][ki]+new)
  assert 0<lo<=hi,(j,lo,hi)
  row['lo_scaled_1e90']=str(lo);row['hi_scaled_1e90']=str(hi)
  row['n7_extension_error']=float(piece['err'][ki])
  row['n7_rest_upper']=float(new)
 result['method']=data['method']+'; n7 explicitly integrated on [0,1/4], n7 tail plus n>=8 globally'
 result['N']=data['N']+cells
 result['n_terms']=7
 result['segments'].append({'left':'0','right':'1/4','cells':cells,'terms':'7 only'})
 with open(output_path,'w') as f:json.dump(result,f,indent=2)
 print('RANK17_N7_ENCLOSURE',len(result['moment_bounds']),'tail0_old',float(old_n7plus_global(0)),'new',float(new_n7_after_quarter_and_n8plus(0)),flush=True)
 return result
if __name__=='__main__':correct(sys.argv[1],sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 100)
