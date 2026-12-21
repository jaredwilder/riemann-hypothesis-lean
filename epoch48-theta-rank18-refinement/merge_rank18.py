"""Exact intersection of two independently enclosed theta moment sets.
Only certified input intervals can contribute to a proof; unknowns remain open.
"""
from pathlib import Path
from fractions import Fraction as F
from certify_hankel_fast import verify,P
import argparse,hashlib,json,sys
sys.set_int_max_str_digits(0)

def merge(frozen_path,tight_path,out_path):
    frozen_bytes=Path(frozen_path).read_bytes()
    original=json.loads(frozen_bytes)
    tight=json.loads(Path(tight_path).read_text())
    assert original['rank']==tight['rank']==18
    assert len(original['moment_bounds'])==37 and len(tight['moment_bounds'])==9
    assert [r['j'] for r in tight['moment_bounds']]==list(range(0,18,2))
    r=json.loads(json.dumps(original))
    ratios={};improved=0
    for idx,b in enumerate(tight['moment_bounds']):
        a=r['moment_bounds'][idx]
        assert a['j']==b['j']
        lo_old=int(a['lo_scaled_1e90']);hi_old=int(a['hi_scaled_1e90'])
        lo_new=int(b['lo_scaled_1e90']);hi_new=int(b['hi_scaled_1e90'])
        assert 0<lo_old<=hi_old and 0<lo_new<=hi_new
        lo=max(lo_old,lo_new);hi=min(hi_old,hi_new)
        assert lo<=hi,('independent certified moment enclosures DISJOINT',a['j'])
        a['lo_scaled_1e90']=str(lo)
        a['hi_scaled_1e90']=str(hi)
        a['low9_rule']='25node_26th_derivative_bernstein_certified'
        ratios[str(a['j'])]={'old_width_scaled':str(hi_old-lo_old),'new_width_scaled':str(hi_new-lo_new),
                             'intersection_width_scaled':str(hi-lo)}
        improved+=(hi-lo)<(hi_old-lo_old)
    r['method']=original.get('method','')+'; intersection with independent 25-node order26 low9 interval enclosure'
    r['low9_refinement']={'new_rule':'25-node, signed Peano kernel Bernstein certified',
                          'improved_moments':improved,
                          'base_sha256':hashlib.sha256(frozen_bytes).hexdigest(),
                          'candidate_sha256':hashlib.sha256(Path(tight_path).read_bytes()).hexdigest()}
    Path(out_path).write_text(json.dumps(r,indent=2)+'\n')
    result=verify(r)
    checks=result['checks'];old=verify(original)
    assert len(checks)==36
    assert all(checks[f'{i}x{i}_shift{t}']['certified'] for t in (0,1) for i in range(1,18))
    assert checks['18x18_shift0']['certified']
    cert=checks['18x18_shift1']['certified']
    if cert:
        lower=F(1)
        for pivot in checks['18x18_shift1']['pivot_lowers']:
            assert pivot>0
            lower*=F(pivot,P)
        assert lower>0
    # An intentionally malformed high moment must not pass the exact proof gate.
    poison=json.loads(json.dumps(r))
    poison['moment_bounds'][35]['lo_scaled_1e90']='1'
    poison['moment_bounds'][35]['hi_scaled_1e90']='1'
    poison_out=verify(poison)
    assert not poison_out['checks']['18x18_shift0']['certified']
    receipt={'rank':18,'source_sha256':r['low9_refinement']['base_sha256'],
             'new_rule':r['low9_refinement']['new_rule'],
             'new_input_sha256':r['low9_refinement']['candidate_sha256'],
             'moments_improved':improved,'old_shifted18_certified':old['checks']['18x18_shift1']['certified'],
             'shifted18_certified':cert,'unshifted18_certified':True,
             'det_shifted_floor_log10':checks['18x18_shift1'].get('exact_det_lower_floor_log10'),
             'negative_control_rejected':True,'ratio_by_moment':ratios,
             'RH_proved':False,'lean_kernel_checked':False,'neural_discovery':False}
    Path(str(out_path)+'.receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print('NEW_RESULT','SHIFTED_RANK18_CERTIFIED' if cert else 'INCONCLUSIVE',
          'tightened_moments',improved,'negative_control','REJECTED',flush=True)
    return cert

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--baseline',default='rank18_incremental_j72_1200.json')
    parser.add_argument('--tight',default='rank18_low9_25n_n7.json')
    parser.add_argument('--output',default='rank18_25node_intersected.json')
    parser.add_argument('--require-closure',action='store_true')
    a=parser.parse_args()
    success=merge(a.baseline,a.tight,a.output)
    if a.require_closure and not success:sys.exit('RANK18_SHIFTED_REMAINS_INCONCLUSIVE')
