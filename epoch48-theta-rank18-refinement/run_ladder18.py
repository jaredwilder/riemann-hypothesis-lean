"""Recompute only nine low-order moments with exact higher-order quadrature."""
from pathlib import Path
import sys,subprocess,argparse
ROOT=Path(__file__).parent.resolve()
def run(*args):
    print('RUN',*args,flush=True)
    subprocess.run([sys.executable,*map(str,args)],cwd=ROOT,check=True)
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--cells',type=int,default=3700)
    ap.add_argument('--workers',type=int,default=2);ap.add_argument('--require-closure',action='store_true')
    a=ap.parse_args()
    assert a.cells>=500
    run('theta25_fast_driver.py','--cells',a.cells,'--workers',a.workers,'--output','rank18_low9_25n_raw.json')
    run('rank18_tail_bridge41_low9.py','rank18_low9_25n_raw.json','rank18_low9_25n_x41.json',48)
    run('rank18_n7_bridge_low9.py','rank18_low9_25n_x41.json','rank18_low9_25n_n7.json',100)
    command=['merge_rank18.py','--baseline','rank18_incremental_j72_1200.json',
             '--tight','rank18_low9_25n_n7.json','--output','rank18_25node_intersected.json']
    if a.require_closure:command.append('--require-closure')
    run(*command)
