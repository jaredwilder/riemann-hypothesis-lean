#!/usr/bin/env python3
"""Independent arithmetic gate for Riemann theta finite Hankel certificate.
Does not itself recompute integrals: use reproduce.sh for full analytic replay.
"""
import json,sys,hashlib
from fractions import Fraction as F
from pathlib import Path
from certify_hankel_fast import coefficient_intervals,ldl,P
from theta_certificate_engine import ERR_C,WEIGHTS,WEIGHT_DEN,tail_upper

def determinant_lower_from_pivots(check):
    assert check['certified']
    q=F(1)
    for a in check['pivot_lowers']:
        assert int(a)>0
        q*=F(int(a),P)
    return q

def audit(moment_file,output=None):
    data=json.loads(Path(moment_file).read_text())
    assert data['rank']==8 and data['n_terms']==6 and data['N']==6000
    assert len(data['moment_bounds'])==17
    assert ERR_C>0
    assert sum(WEIGHTS)==WEIGHT_DEN
    assert F(7,6)**4*F(3,8)**13<F(1,2)
    assert all(data['moment_bounds'][k]['j']==2*k for k in range(17))
    # Exact enclosure and interval LDL recomputed from source moment rows.
    mu=coefficient_intervals(data['moment_bounds'])
    results={}
    for shift in (0,1):
        H=[[mu[i+j+shift] for j in range(8)] for i in range(8)]
        check=ldl(H)
        assert check['certified'],(shift,check)
        bound=determinant_lower_from_pivots(check)
        threshold=F(1,10**(221 if shift==0 else 252))
        assert bound>threshold,(shift,bound)
        results[f'shift{shift}']={'all_pivots_positive':True,'det_lower_gt_10_exp':-(221 if shift==0 else 252),
             'pivot_lower_numerators':[str(x) for x in check['pivot_lowers']]}
    # Negative control: corrupt the last moment enclosure while preserving positive inputs.
    # Mutating I_32 by a factor of two must break at least one 8x8 positivity gate.
    bad=json.loads(json.dumps(data))
    for k in ('lo_scaled_1e90','hi_scaled_1e90'):
        bad['moment_bounds'][-1][k]=str(int(bad['moment_bounds'][-1][k])*2)
    bad_mu=coefficient_intervals(bad['moment_bounds'])
    bad_check=ldl([[bad_mu[i+j+1] for j in range(8)] for i in range(8)])
    assert not bad_check['certified'],'Corrupted highest moment unexpectedly passed'
    # Earlier 6x6 certificate intervals must overlap where the same moment appears.
    old=Path(__file__).parent/'baseline_6x6_moments.json'
    if old.exists():
        prior=json.loads(old.read_text())
        for i in range(13):
            a=data['moment_bounds'][i];b=prior['moment_bounds'][i]
            lo1,hi1=int(a['lo_scaled_1e90']),int(a['hi_scaled_1e90'])
            lo2,hi2=int(b['lo_scaled_1e50'])*10**40,int(b['hi_scaled_1e50'])*10**40
            assert max(lo1,lo2)<=min(hi1,hi2),(i,'inconsistent independent enclosures')
    report={'status':'EXACT_AUDIT_PASS','moment_file_sha256':hashlib.sha256(Path(moment_file).read_bytes()).hexdigest(),
            'quadrature_peano_coefficient':str(ERR_C),'rank':8,'terms':6,'cells':6000,
            'negative_control':'REJECTED','checks':results}
    if output:Path(output).write_text(json.dumps(report,indent=2)+'\n')
    print('EXACT_AUDIT_PASS: 16 positive pivots, two exact determinant thresholds, negative control')
    return report
if __name__=='__main__':audit(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else None)
