#!/usr/bin/env python3
"""Rank-17 theta Hankel independent replay.

Fast mode: repeat exact n=7 correction from frozen independently-generated
rank-17 X=4.1 enclosures, then two arithmetic proof checkers.
Full mode: recompute rank-17 6000-cell quadrature from exact rational source,
extend x=4 to x=4.1, apply n=7 corrective term; compare every 1e90 integer
interval endpoint to frozen certificate, then audit.

A finite computer-assisted result, NOT RH or Lean proof.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
FROZEN=ROOT/'rank17_7term_split_cert.json'

def run(args):
    print('RUN', ' '.join(args),flush=True)
    subprocess.run([sys.executable,*args], cwd=ROOT, check=True)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--full',action='store_true',help='rerun 6000-cell rational quadrature')
    p.add_argument('--workers',type=int,default=4)
    a=p.parse_args()
    frozen=json.loads(FROZEN.read_text())
    assert len(frozen['moment_bounds']) == 35
    with TemporaryDirectory(prefix='theta17_') as td:
        temp=Path(td)
        if a.full:
            raw=temp/'raw.json'
            run(['theta_certificate_23node.py','--rank','17','--terms','6','--cells','6000','--workers',str(a.workers),'--output',str(raw)])
        else:
            raw=ROOT/'rank17_23node_6000_raw.json'
        extended=temp/'x41.json'
        run(['rank17_tail_bridge41.py',str(raw),str(extended),'48'])
        split=temp/'n7.json'
        run(['rank17_n7_bridge.py',str(extended),str(split),'100'])
        result=json.loads(split.read_text())
        for field in ['method','N','rank','n_terms','moment_bounds','segments']:
            assert result[field] == frozen[field],f'{field}: frozen mismatch'
        print('RANK17_INTERVALS_MATCH_FROZEN: 35/35',flush=True)
        run(['audit_rank17.py',str(split),str(ROOT/'rank17_preconditioner_integer.json'),str(ROOT/'rank16_23node_3500_tight171n7.json'),str(temp/'audit.json')])
        audit=json.loads((temp/'audit.json').read_text())
        assert audit['leading_principal_minor_checks']==34
        assert audit['gershgorin_strict_rows']==34
        assert audit['negative_control']=='REJECTED'
    sha=hashlib.sha256(FROZEN.read_bytes()).hexdigest()
    assert sha=='11db7db7662e4db3e9cd6b30932134873707e15756e1e329dc972668fb3f41af'
    print(json.dumps({'result':'PASS','full_from_rational_source':a.full,'exact_Hankel_checks':34,'Gershgorin_rows':34,'SHA256':sha},indent=2))

if __name__=='__main__':main()
