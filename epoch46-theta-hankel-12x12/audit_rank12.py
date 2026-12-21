#!/usr/bin/env python3
"""Independent integer/rational audit of regenerated finite 12x12 theta Hankel certificate."""
import json,sys,hashlib
from pathlib import Path
from fractions import Fraction as F
from theta_certificate_17node import D,NODES,ERR_C,WEIGHTS,WEIGHT_DEN
from certify_hankel_fast import verify,P
from tighten_tail import old_tail,new_tail
def audit(filename):
    data=json.loads(Path(filename).read_text())
    assert data['rank']==12 and data['N']==3500 and data['n_terms']==6
    assert D==18 and NODES==17 and sum(WEIGHTS)==WEIGHT_DEN
    assert ERR_C==F(193475323,5752328703162954841180713517056000)
    assert len(data['moment_bounds'])==25
    assert all(old_tail(j)>new_tail(j) for j in range(0,49,2))
    result=verify(data)
    assert result['all_certified']
    for shift,exp in ((0,527),(1,575)):
        piv=result['checks'][f'12x12_shift{shift}']['pivot_lowers']
        det=F(1)
        for v in piv:
            assert int(v)>0
            det*=F(int(v),P)
        assert det>F(1,10**exp)
    bad=json.loads(json.dumps(data))
    for k in ('lo_scaled_1e90','hi_scaled_1e90'):
        bad['moment_bounds'][-1][k]=str(2*int(bad['moment_bounds'][-1][k]))
    assert not verify(bad)['checks']['12x12_shift1']['certified']
    print('EXACT_RATIONAL_AUDIT_PASS 24/24; corrupted highest moment rejected')
    return {'status':'PASS','rank':12,'leading_minors':24,'negative_control':'REJECTED',
        'source_sha256':hashlib.sha256(Path(filename).read_bytes()).hexdigest(),'not_lean':True,'not_rh':True}
if __name__=='__main__':
    out=audit(sys.argv[1])
    if len(sys.argv)>2:Path(sys.argv[2]).write_text(json.dumps(out,indent=2)+'\n')
