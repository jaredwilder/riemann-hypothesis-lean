#!/usr/bin/env python3
"""Cold rank-17 exact-rational theta Hankel replay. Finite theorem; not RH or Lean."""
import argparse, copy, hashlib, json, sys
from pathlib import Path
from fractions import Fraction as F
from math import comb, factorial
root=Path(__file__).resolve().parent
sibling=root.parent/'epoch45-theta-hankel-16x16'
if sibling.is_dir(): sys.path.insert(0,str(sibling))
import theta_certificate_23node as base
from rational_core import S,PI_LO,PI_HI,exp_pos_br,exp_neg_point,down,up
from certify_hankel_fast import verify,P
X=F(41,10)
def old_omitted(j):
 n=7
 return F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
def far_x41(j):
 assert PI_LO*exp_pos_br(X)[0]>189*S*S
 assert 2*PI_HI*PI_HI<20*S*S
 assert exp_pos_br(F(369,80))[1]<110*S and 110**2<15000
 total=F(0)
 for n in range(1,7):
  rate=F(189*n*n)-F(9,4)
  integ=sum(F(comb(j,k))*X**(j-k)*factorial(k)/rate**(k+1) for k in range(j+1))
  total+=F(300000*n**4)*F(exp_neg_point(189*n*n*S,False),S)*integ
 return total
def n7_plus_n8_tail(j):
 assert PI_LO*49*exp_pos_br(F(1,4))[0]>197*S*S
 assert 2*PI_HI*PI_HI<20*S*S
 assert exp_pos_br(F(9,16))[1]<2*S
 n=8
 assert F(n+1,n)**4*F(3,8)**(2*n+1)<F(1,21)
 omitted=F(21*n**4*factorial(j))*F(exp_neg_point(n*n*PI_LO,False),S)/(F(n*n*PI_LO,S)-F(9,4))**(j+1)
 rate=F(197)-F(9,4)
 integ=sum(F(comb(j,k))*F(1,4)**(j-k)*factorial(k)/rate**(k+1) for k in range(j+1))
 return omitted+F(40*7**4)*F(exp_neg_point(197*S,False),S)*integ
def run(raw_file=None,output='ci_rank17_certified.json',workers=4):
 if raw_file: raw=json.loads(Path(raw_file).read_text())
 else: raw=base.compute_adaptive(6000,workers,rank=17,terms=6)
 assert raw['rank']==17 and raw['n_terms']==6 and len(raw['moment_bounds'])==35
 base.JMAX=68; base.TERMS=6
 segment=base.compute_segment(F(4),X,48)
 data=copy.deepcopy(raw)
 for idx,row in enumerate(data['moment_bounds']):
  j=row['j'];old=base.tail_upper(j);new=old_omitted(j)+far_x41(j)
  lo=int(row['lo_scaled_1e90'])+down(segment['clo'][idx]-segment['err'][idx])
  hi=int(row['hi_scaled_1e90'])-down(old)+up(segment['chi'][idx]+segment['err'][idx]+new)
  assert lo>0 and lo<=hi
  row['lo_scaled_1e90']=str(lo);row['hi_scaled_1e90']=str(hi)
 base.TERMS=7
 orig_kernel,orig_damp=base.kernel_interval,base.damp_br
 try:
  base.kernel_interval=lambda n,*a:orig_kernel(n,*a) if n==7 else (0,0)
  base.damp_br=lambda n,*a:orig_damp(n,*a) if n==7 else (0,0)
  piece=base.compute_segment(F(0),F(1,4),100)
 finally:
  base.kernel_interval,base.damp_br=orig_kernel,orig_damp
 for idx,row in enumerate(data['moment_bounds']):
  j=row['j']
  lo=int(row['lo_scaled_1e90'])+down(piece['clo'][idx]-piece['err'][idx])
  hi=int(row['hi_scaled_1e90'])-down(old_omitted(j))+up(piece['chi'][idx]+piece['err'][idx]+n7_plus_n8_tail(j))
  assert lo>0 and lo<=hi
  row['lo_scaled_1e90']=str(lo);row['hi_scaled_1e90']=str(hi)
 data['method']+='; rigorous X41 and isolated n7 repairs'
 data['n_terms']=7;data['N']+=148
 Path(output).write_text(json.dumps(data,indent=2)+'\n')
 result=verify(data)
 assert len(result['checks'])==34 and result['all_certified']
 bounds={}
 for shift,exp in ((0,1106),(1,1176)):
  piv=result['checks'][f'17x17_shift{shift}']['pivot_lowers']
  product=F(1)
  for value in piv:
   assert value>0
   product*=F(value,P)
  assert product>F(1,10**exp)
  bounds[str(shift)]=f'>10^-{exp}'
 corrupt=copy.deepcopy(data)
 for field in ('lo_scaled_1e90','hi_scaled_1e90'):
  corrupt['moment_bounds'][-1][field]=str(2*int(corrupt['moment_bounds'][-1][field]))
 assert not verify(corrupt)['all_certified']
 receipt={'status':'EXACT_RANK17_REPLAY_PASS','leading_checks':34,'det_bounds':bounds,
  'negative_control':'REJECTED','moment_sha256':hashlib.sha256(Path(output).read_bytes()).hexdigest(),
  'lean_kernel_checked':False,'RH_proved':False}
 Path('ci_rank17_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 print('EXACT_RANK17_REPLAY_PASS: 34/34; negative control rejected; determinants',bounds,flush=True)
 return receipt
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--raw');p.add_argument('--workers',type=int,default=4)
 p.add_argument('--output',default='ci_rank17_certified.json')
 a=p.parse_args()
 run(a.raw,a.output,a.workers)
