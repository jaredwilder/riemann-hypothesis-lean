#!/usr/bin/env python3
"""Incremental rank18 2-moment replay; --full regenerates both quadrature passes."""
import argparse,json,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def run(*cmd):subprocess.run([sys.executable,*map(str,cmd)],cwd=ROOT,check=True)

def main():
 p=argparse.ArgumentParser();p.add_argument('--full',action='store_true');p.add_argument('--workers',type=int,default=2);args=p.parse_args()
 if args.full:
  run('theta_certificate_23node.py','--rank',18,'--terms',6,'--cells',500,'--workers',args.workers,'--output','replay_500_raw.json')
  run('rank18_tail_bridge41.py','replay_500_raw.json','replay_500_x41.json',48)
  run('rank18_n7_bridge.py','replay_500_x41.json','replay_500_n7.json',100)
  run('theta_certificate_23node_moment72.py','--rank',18,'--terms',6,'--cells',1200,'--workers',args.workers,'--output','replay_j72_raw.json')
  run('rank18_tail_bridge41_moment72.py','replay_j72_raw.json','replay_j72_x41.json',48)
  run('rank18_n7_bridge_moment72.py','replay_j72_x41.json','replay_j72_n7.json',100)
  a=json.load(open('replay_500_n7.json'))
  b=json.load(open('replay_j72_n7.json'))
  frozen1=json.load(open('rank18_500_n7.json'))
  frozen2=json.load(open('rank18_j72_1200_n7.json'))
  assert a['moment_bounds']==frozen1['moment_bounds']
  assert b['moment_bounds']==frozen2['moment_bounds']
  print('FULL REGENERATION EXACT ENDPOINT MATCH: 37+1 MOMENTS')
 else:
  a=json.load(open('rank18_500_n7.json'))
  b=json.load(open('rank18_j72_1200_n7.json'))
 old=json.load(open('rank17_7term_split_cert.json'))
 merged=json.loads(json.dumps(old));merged['rank']=18
 merged['moment_bounds'].extend(a['moment_bounds'][-2:]);merged['moment_bounds'][-1]=b['moment_bounds'][0]
 frozen=json.load(open('rank18_incremental_j72_1200.json'))
 for j,x in enumerate(merged['moment_bounds']):
  assert x['j']==frozen['moment_bounds'][j]['j']
  assert x['lo_scaled_1e90']==frozen['moment_bounds'][j]['lo_scaled_1e90']
  assert x['hi_scaled_1e90']==frozen['moment_bounds'][j]['hi_scaled_1e90']
 run('audit_rank18_partial.py')
if __name__=='__main__':main()
