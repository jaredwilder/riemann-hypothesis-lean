#!/usr/bin/env python3
"""Independent exact-rational audit of frozen rank-16 Riemann-theta moment certificate.

Does not independently establish analytic majorant validity: code and inequalities
must still be reviewed by mathematicians/Lean formalizers.
"""
import json, hashlib, sys
from fractions import Fraction as F
from pathlib import Path
from rational_core import S, PI_LO, PI_HI, exp_pos_br
from theta_certificate_23node import D, NODES, ERR_C, WEIGHTS, WEIGHT_DEN
from tighten_tail_171_n7 import new_tail, old_tail
from certify_hankel_fast import verify, P


def audit(data_path, audit_path='rank16_audit.json', baseline_path='rank16_21node_3500_tight.json'):
    p = Path(data_path)
    data = json.loads(p.read_text())
    assert data['rank'] == 16 and data['N'] == 3500 and data['n_terms'] == 6
    assert len(data['moment_bounds']) == 33
    assert [r['j'] for r in data['moment_bounds']] == list(range(0, 65, 2))
    assert D == 24 and NODES == 23 and sum(WEIGHTS) == WEIGHT_DEN
    assert ERR_C > 0
    assert PI_LO * exp_pos_br(F(4))[0] > 171*S*S
    assert 2*PI_HI*PI_HI < 20*S*S
    assert F(8, 7)**4 * F(3, 8)**15 < F(1, 21)
    assert all(new_tail(j) < old_tail(j) for j in range(0, 65, 2))
    final = verify(data)
    assert final['all_certified'], 'RANK16_CERTIFICATE_NOT_CLOSED'
    lower_bounds = {}
    for shift, exponent in ((0, 972), (1, 1038)):
        r = final['checks'][f'16x16_shift{shift}']
        lo = F(1)
        for pivot in r['pivot_lowers']:
            assert pivot > 0
            lo *= F(pivot, P)
        assert lo > F(1, 10**exponent), shift
        lower_bounds[f'shift{shift}'] = f'>10^-{exponent}'
    # Independently generated prior lower-order-rule intervals must overlap,
    # not necessarily nest (independent quadrature representations).
    old_p = Path(baseline_path)
    overlap = None
    if old_p.exists():
        old = json.loads(old_p.read_text())
        assert len(old['moment_bounds']) == 33
        for x,y in zip(old['moment_bounds'],data['moment_bounds']):
            assert x['j'] == y['j']
            assert max(int(x['lo_scaled_1e90']),int(y['lo_scaled_1e90'])) <= min(int(x['hi_scaled_1e90']),int(y['hi_scaled_1e90'])), x['j']
        overlap = 33
    # Negative control: deliberately incorrect last moment is rejected.
    bad = json.loads(json.dumps(data))
    for key in ('lo_scaled_1e90','hi_scaled_1e90'):
        bad['moment_bounds'][-1][key] = str(int(bad['moment_bounds'][-1][key])*2)
    bad_result = verify(bad)
    assert not bad_result['checks']['16x16_shift1']['certified']
    receipt = {'status':'EXACT_RATIONAL_AUDIT_PASS','rank':16,'leading_minors_checked':32,
        'quadrature_nodes':23,'derivative_order':24,'error_coefficient':str(ERR_C),
        'det_lower_bounds':lower_bounds,'negative_control':'REJECTED',
        'independent_overlap_moments':overlap,
        'moment_file_sha256': hashlib.sha256(p.read_bytes()).hexdigest(),
        'claim':'finite computer-assisted matrix positivity only',
        'lean_kernel_checked':False,'rh_proved':False,'neural_discovery':False}
    if audit_path:Path(audit_path).write_text(json.dumps(receipt,indent=2)+'\n')
    print('EXACT_RATIONAL_AUDIT_PASS: 32/32; negative control REJECTED; overlap',overlap)
    return receipt

if __name__=='__main__':audit(sys.argv[1],sys.argv[2] if len(sys.argv)>2 else 'rank16_audit.json')
