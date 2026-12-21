"""Offline positive control for lagarias_gen2.py: re-derive every block of a kernel-CLEAN file with gen2's math.
usage: python gen2_control.py FILE.CLEAN.lean   -> MATCH n/n or the first mismatch"""
import math, re, sys
from fractions import Fraction as Fr
src = open(sys.argv[1], encoding="utf-8").read()
pat = re.compile(r"apply block (\d+) (\d+) (\d+) .*?H_ge \d+ (\d+) (\d+) .*?anchor _ \S+ (\d+) (\d+) \((\d+)/(\d+)\).*?allOK2_spec \d+ \d+ \d+ (\d+)", re.S)
rows = pat.findall(src)
D = 10**6; ok = 0; bad = []
for m, e, mx, Dd, c, k, j, sn, sd, b in rows:
    m, e = int(m), int(e)
    c2 = sum(D // q for q in range(1, m + 1)); h = Fr(c2, D)
    t = Fr(math.floor(math.log(c2 / D) * 10**4) - 1, 10**4)
    want = (c2, int(h), int(t), t - int(t), math.isqrt(e), max(sum(d for d in range(1, n + 1) if n % d == 0) for n in range(m, e + 1)))
    got = (int(c), int(k), int(j), Fr(int(sn), int(sd)), int(b), None)
    if want[:5] == got[:5] and int(mx) >= want[5]:
        ok += 1
    else:
        bad.append((m, e, want[:5], got[:5], int(mx), want[5]))
print("MATCH %d/%d" % (ok, len(rows)) if not bad else "MISMATCH %s" % (bad[0],))
