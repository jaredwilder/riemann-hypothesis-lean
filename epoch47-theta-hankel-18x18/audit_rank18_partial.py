#!/usr/bin/env python3
"""Dual exact proof of H18 unshifted PD; fail-closed for shifted unproven target.
Uses frozen input moment intervals. Does not itself verify underlying analytic majorants.
"""
import sys, json, hashlib
sys.set_int_max_str_digits(0)
from pathlib import Path
from fractions import Fraction as F
from certify_hankel_fast import verify,P
from gershgorin_rank18_integer_verify import verify as gersh

def audit(path='rank18_incremental_j72_1200.json',out='rank18_partial_audit.json'):
 data=json.load(open(path))
 rows=data['moment_bounds'];assert data['rank']==18 and len(rows)==37
 assert [r['j'] for r in rows]==list(range(0,74,2))
 assert all(0<int(r['lo_scaled_1e90'])<=int(r['hi_scaled_1e90']) for r in rows)
 x=verify(data)
 assert len(x['checks'])==36
 assert all(x['checks'][f'{i}x{i}_shift0']['certified'] for i in range(1,19))
 assert all(x['checks'][f'{i}x{i}_shift1']['certified'] for i in range(1,18))
 assert not x['checks']['18x18_shift1']['certified']
 proof=x['checks']['18x18_shift0']
 assert proof['certified']
 lower=F(1)
 for pivot in proof['pivot_lowers']:
  assert pivot>0;lower*=F(pivot,P)
 assert lower>F(1,10**1247)
 g=gersh(path,'rank18_preconditioner_integer.json')
 assert g['0']['certified'] and g['0']['strict_rows']==18
 assert not g['1']['certified']
 base_path=Path('rank17_7term_split_cert.json')
 assert hashlib.sha256(base_path.read_bytes()).hexdigest()=='11db7db7662e4db3e9cd6b30932134873707e15756e1e329dc972668fb3f41af'
 old=json.loads(base_path.read_text())['moment_bounds']
 for a,b in zip(rows,old):
  assert a['j']==b['j']
  assert a['lo_scaled_1e90']==b['lo_scaled_1e90']
  assert a['hi_scaled_1e90']==b['hi_scaled_1e90']
 poisoned=json.loads(json.dumps(data))
 for k in ('lo_scaled_1e90','hi_scaled_1e90'):
  poisoned['moment_bounds'][35][k]='1'
 reject=verify(poisoned)
 assert not reject['checks']['18x18_shift0']['certified']
 receipt={'status':'FINITE_RANK18_UNSHIFTED_CERTIFIED','rank':18,
  'unshifted_leading_minors':18,'gershgorin_strict_rows':18,
  'unshifted_det_lower':'10^-1247','shifted_18x18':'INCONCLUSIVE',
  'shifted_lower_order_checks':17,'poison_moment70':'REJECTED',
  'reused_rank17_moments':35,
  'input_sha256':hashlib.sha256(Path(path).read_bytes()).hexdigest(),
  'lean_kernel_checked':False,'RH_proved':False,'neural_discovery':False}
 Path(out).write_text(json.dumps(receipt,indent=2)+'\n')
 print('PASS: H18 unshifted 18/18 LDL, 18/18 integer Gershgorin; shifted pivot18 INCONCLUSIVE; poison rejected')
 return receipt
if __name__=='__main__':audit(*(sys.argv[1:]))
