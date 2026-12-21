#!/usr/bin/env python3
"""Exact arithmetic audit of rank-9 Riemann theta finite Hankel certificate."""
import json,sys,hashlib
from fractions import Fraction as F
from pathlib import Path
from certify_hankel_fast import coefficient_intervals,ldl,P
from theta_certificate_engine import ERR_C,WEIGHTS,WEIGHT_DEN

def det_lower(check):
    assert check['certified']
    q=F(1)
    for a in check['pivot_lowers']:
        assert int(a)>0
        q*=F(int(a),P)
    return q

def audit(path,out=None):
    data=json.loads(Path(path).read_text())
    assert data['rank']==9 and data['n_terms']==6 and data['N']==6000
    assert len(data['moment_bounds'])==19
    assert ERR_C==F(251,1124552085136736256000)
    assert sum(WEIGHTS)==WEIGHT_DEN
    assert F(8,7)**4*F(3,8)**15<F(1,2)
    mu=coefficient_intervals(data['moment_bounds'])
    checks={}
    for shift,threshold in [(0,285),(1,320)]:
        H=[[mu[i+j+shift] for j in range(9)] for i in range(9)]
        r=ldl(H)
        assert r['certified'],(shift,r)
        assert det_lower(r)>F(1,10**threshold)
        checks[f'shift{shift}']={'positive_pivots':9,'det_lower_gt':f'1e-{threshold}'}
    bad=json.loads(json.dumps(data))
    for k in ('lo_scaled_1e90','hi_scaled_1e90'):
        bad['moment_bounds'][-1][k]=str(int(bad['moment_bounds'][-1][k])*2)
    bad_mu=coefficient_intervals(bad['moment_bounds'])
    bad_check=ldl([[bad_mu[i+j+1] for j in range(9)] for i in range(9)])
    assert not bad_check['certified'],'corrupted highest moment passed'
    prior=json.loads((Path(__file__).parent/'baseline_8x8_moments.json').read_text())
    for i in range(17):
        a=data['moment_bounds'][i];b=prior['moment_bounds'][i]
        assert max(int(a['lo_scaled_1e90']),int(b['lo_scaled_1e90']))<=min(int(a['hi_scaled_1e90']),int(b['hi_scaled_1e90'])),i
    result={'status':'EXACT_AUDIT_PASS','rank':9,'n_terms':6,'cells':6000,
            'moment_file_sha256':hashlib.sha256(Path(path).read_bytes()).hexdigest(),
            'peano_error_constant':str(ERR_C),'negative_control':'REJECTED','checks':checks}
    if out:Path(out).write_text(json.dumps(result,indent=2)+'\n')
    print('EXACT_AUDIT_PASS rank9: 18/18 leading minor checks, exact det bounds, corrupted moment rejected')
    return result
if __name__=='__main__':audit(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None)
