#!/usr/bin/env python3
"""Independent integer-only rank17 Hankel audit, including separate Gershgorin proof.
Does not replace mathematical review of analytic enclosure lemmas.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
import json,sys
from certify_hankel_fast import verify as ldl_verify,P
from gershgorin_integer_verify import verify as gershgorin_verify
from rank17_n7_bridge import old_n7plus_global,new_n7_after_quarter_and_n8plus
from rank17_tail_bridge41 import new_tail as x41_tail

def audit(file='rank17_7term_split_cert.json',pre='rank17_preconditioner_integer.json',base='rank16_23node_3500_tight171n7.json',output='rank17_audit.json'):
 data=json.load(open(file));rows=data['moment_bounds']
 assert data['rank']==17 and data['n_terms']==7 and len(rows)==35
 assert [r['j'] for r in rows]==list(range(0,69,2))
 assert all(0<int(x['lo_scaled_1e90'])<=int(x['hi_scaled_1e90']) for x in rows)
 assert new_n7_after_quarter_and_n8plus(0)*10**12<old_n7plus_global(0)
 assert x41_tail(68)>0
 ld=ldl_verify(data)
 assert ld['all_certified'],('LDL failed',[(k,v.get('failed_pivot')) for k,v in ld['checks'].items() if not v['certified']])
 assert len(ld['checks'])==34
 det={}
 for shift,exp in ((0,1106),(1,1176)):
  q=ld['checks'][f'17x17_shift{shift}']
  product=F(1)
  for v in q['pivot_lowers']:
   assert v>0;product*=F(v,P)
  assert product>F(1,10**exp)
  det[str(shift)]=f'>10^-{exp}'
 gr=gershgorin_verify(file,pre)
 assert all(t['certified'] and t['strict_rows']==17 for t in gr.values())
 baseline=json.load(open(base))['moment_bounds'];assert len(baseline)==33
 for a,b in zip(rows,baseline):
  assert a['j']==b['j']
  assert max(int(a['lo_scaled_1e90']),int(b['lo_scaled_1e90']))<=min(int(a['hi_scaled_1e90']),int(b['hi_scaled_1e90']))
 # Poison highest moment; checker must refuse a forged certificate.
 poisoned=json.loads(json.dumps(data))
 for k in ('lo_scaled_1e90','hi_scaled_1e90'):
  poisoned['moment_bounds'][-1][k]=str(2*int(poisoned['moment_bounds'][-1][k]))
 reject=ldl_verify(poisoned)
 assert not reject['all_certified'] and not reject['checks']['17x17_shift1']['certified']
 receipt={'result':'EXACT_RATIONAL_RANK17_PASS','rank':17,'leading_principal_minor_checks':34,
  'gershgorin_strict_rows':34,'determinant_lower_bounds':det,'negative_control':'REJECTED',
  'independent_rank16_overlap':33,
  'missing_n7_tail_reduction_factor_lower':'>1000000000000',
  'moment_input_sha256':sha256(Path(file).read_bytes()).hexdigest(),
  'certificate_kind':'FINITE_COMPUTER_ASSISTED_ANALYTIC_INEQUALITIES',
  'lean_kernel_checked':False,'riemann_hypothesis_proved':False,'neural_policy_discovery':False}
 if output:Path(output).write_text(json.dumps(receipt,indent=2)+'\n')
 print('RANK17_DUAL_EXACT_AUDIT_PASS: 34/34 LDL; 34/34 Gershgorin rows; negative control rejected; overlap 33/33')
 return receipt
if __name__=='__main__':
 audit(*sys.argv[1:])
