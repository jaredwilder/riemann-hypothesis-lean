#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python3 theta_certificate_17node.py --rank 12 --terms 6 --cells 3500 --workers "${THETA_WORKERS:-2}" --output rank12_raw.json
python3 tighten_tail.py rank12_raw.json rank12_moments.json
python3 certify_hankel_fast.py rank12_moments.json --output rank12_hankel.json
python3 audit_rank12.py rank12_moments.json rank12_audit.json
echo RANK12_EXACT_RATIONAL_CERTIFICATE_PASS
