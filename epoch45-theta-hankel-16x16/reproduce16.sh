#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 theta_certificate_23node.py --rank 16 --terms 6 --cells 3500 --workers "${WORKERS:-4}" --output replay_raw.json
python3 tighten_tail_171_n7.py replay_raw.json replay_certified.json
python3 certify_hankel_fast.py replay_certified.json --output replay_hankel.json
python3 audit_rank16.py replay_certified.json replay_audit.json rank16_21node_3500_tight.json
python3 - <<'PY'
import json
new=json.load(open('replay_certified.json'))
old=json.load(open('rank16_23node_3500_tight171n7.json'))
assert new['moment_bounds']==old['moment_bounds'], 'regenerated interval mismatch'
assert new['segments']==old['segments'], 'regenerated segments mismatch'
print('REPRODUCED: moment enclosures and segment allocation identical to frozen certificate')
PY
