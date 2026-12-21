#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 theta_certificate_engine.py --rank 9 --terms 6 --cells 6000 --workers 4 --output replay_moments.json
python3 certify_hankel_fast.py replay_moments.json --output replay_hankel.json
python3 audit_frontier.py replay_moments.json replay_audit.json
printf 'EXACT_RATIONAL_THETA_9X9_CERTIFICATE_PASS\n'
