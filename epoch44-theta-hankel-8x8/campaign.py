#!/usr/bin/env python3
"""Deterministic strategy search over exact-rational theta certificates.
Learns nothing; generates auditable traces suitable for future MathLM training.
"""
import argparse,json,time,subprocess,sys
from pathlib import Path
from theta_certificate_engine import compute_adaptive
from certify_hankel_fast import verify

def run(rank=8,workers=4,initial_terms=3,initial_cells=3000,max_rounds=6,output='campaign.json'):
    terms=initial_terms;cells=initial_cells;trace=[]
    for round_index in range(max_rounds):
        start=time.monotonic()
        path=Path(output).with_name(f"campaign_rank{rank}_terms{terms}_cells{cells}.json")
        cache_hit=path.exists()
        if not cache_hit:
            subprocess.run([sys.executable,str(Path(__file__).with_name('theta_certificate_engine.py')),
                '--rank',str(rank),'--terms',str(terms),'--cells',str(cells),
                '--workers',str(workers),'--output',str(path)],check=True,
                stdout=subprocess.DEVNULL,stderr=subprocess.PIPE,timeout=180)
        moments=json.loads(path.read_text())
        check=verify(moments)
        n_pass=sum(int(v['certified']) for v in check['checks'].values())
        failed=[k for k,v in check['checks'].items() if not v['certified']]
        quad=float(moments['moment_bounds'][0]['quadrature_error'])
        tail=float(moments['moment_bounds'][0]['tail_upper'])
        row={'round':round_index+1,'state':{'rank':rank,'n_terms':terms,'cells':cells,
               'j0_tail_over_quadrature':tail/max(quad,1e-300)},
             'result':{'certified':check['all_certified'],'passed_minors':n_pass,
                       'total_minors':2*rank,'failed_minors':failed,'certificate_compute_seconds':moments.get('elapsed_seconds'),'cache_hit':cache_hit,'search_step_seconds':round(time.monotonic()-start,3)}}
        if check['all_certified']:
            row['action']='STOP_CERTIFIED';trace.append(row)
            Path(output).with_suffix('.moments.json').write_text(json.dumps(moments,indent=2)+'\n')
            Path(output).with_suffix('.hankel.json').write_text(json.dumps(check,indent=2)+'\n')
            break
        if tail>100*quad and terms<6:
            row['action']='INTEGRATE_MORE_THETA_SERIES_TERMS'
            terms=6
        else:
            row['action']='DOUBLE_ADAPTIVE_QUADRATURE_CELLS'
            cells*=2
        trace.append(row)
    result={'status':'CERTIFIED' if trace[-1]['result']['certified'] else 'OPEN',
            'rank':rank,'strategy':'deterministic error-budget-guided proof search',
            'not_neural_model':True,'not_lean_kernel':True,'trace':trace}
    Path(output).write_text(json.dumps(result,indent=2)+'\n')
    for row in trace:print('ROUND',row['round'],row['state'],'PASS',row['result']['passed_minors'],'/',row['result']['total_minors'],'ACTION',row['action'],flush=True)
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--output',default='campaign.json');p.add_argument('--workers',type=int,default=4);p.add_argument('--rank',type=int,default=8);p.add_argument('--max-rounds',type=int,default=6);args=p.parse_args()
    r=run(rank=args.rank,workers=args.workers,max_rounds=args.max_rounds,output=args.output)
    if r['status']!='CERTIFIED':raise SystemExit(1)
