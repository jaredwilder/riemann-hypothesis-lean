"""Lagarias band generator with the sqrt(n) divisor sum (allOK2_spec), rebuilt 10-28 from the shape of
LagariasUpTo5040.CLEAN.lean / Lagarias5041to9000.lean (the original generator was never saved).

usage: python lagarias_gen2.py LO HI OUT.lean NAME [MAXLEN]
  proves  theorem lagarias_<NAME> : ∀ n, LO ≤ n → n ≤ HI → Lag n
  NAME must contain no digits: kcheck's pipeline mangles digit/underscore runs in names (10-28 receipt:
  lagarias_5041_to_9000 -> 'Unknown constant lagarias_1571...').
The prelude (Lag, block, anchor, sqs, allOK2_spec ...) is copied from LagariasUpTo5040.CLEAN.lean up to its first blk_.
"""
import math, sys, os
from fractions import Fraction as Fr

LO, HI, out, NAME = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4]
MAXLEN = int(sys.argv[5]) if len(sys.argv) > 5 else 840
assert LO >= 2 and not any(ch.isdigit() for ch in NAME), "LO >= 2 and NAME without digits"
D = 10**6
sig = [0] * (HI + 1)
for d in range(1, HI + 1):
    for m in range(d, HI + 1, d):
        sig[m] += d
H = [0.0] * (HI + 1)
for n in range(1, HI + 1):
    H[n] = H[n - 1] + 1 / n
F = lambda h: h + math.exp(h) * math.log(h)

m = LO; blocks = []
while m <= HI:
    c = 0.995 * F(H[m]); e = m; mx = sig[m]
    while e + 1 <= HI and e + 1 - m < MAXLEN and max(mx, sig[e + 1]) <= c:
        e += 1; mx = max(mx, sig[e])
    blocks.append((m, e, mx)); m = e + 1

el = Fr(27182818283, 10**10); eu = Fr(27182818286, 10**10)
P = lambda x: 1 + x + x**2 / 2 + x**3 / 6 + x**4 / 24 + x**5 / 120
names = []; body = []
for (m, e, mx) in blocks:
    c = sum(D // k for k in range(1, m + 1)); h = Fr(c, D); k = int(h); x = h - k
    A = el**k * (P(x) - x**6 * Fr(7, 4320))
    t = Fr(math.floor(math.log(c / D) * 10**4) - 1, 10**4); j = int(t); s = t - j
    Q = eu**j * (P(s) + s**6 * Fr(7, 4320))
    assert Q <= h and A > 0 and t > 0, (m,)
    assert h + A * t >= mx, (m, float(h + A * t), mx)
    b = math.isqrt(e)
    assert e < (b + 1) * (b + 1)
    nm = "blk_%d_%d" % (m, e); names.append((m, e, nm))
    body.append(f"""theorem {nm} : ∀ n ∈ Finset.Icc ({m}:ℕ) {e}, Lag n := by
  apply block {m} {e} {mx} (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ (({c}:ℕ):ℝ)/(({D}:ℕ):ℝ)) (H_ge {m} {D} {c} (by norm_num) (by decide +kernel)))
    exact anchor _ ((({c}:ℕ):ℝ)/(({D}:ℕ):ℝ)) {k} {j} ({s.numerator}/{s.denominator}) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec {m} {e} {mx} {b} (by norm_num) (by decide +kernel)
""")

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "LagariasUpTo5040.CLEAN.lean"), encoding="utf-8").read()
head = src[:src.index("theorem blk_")]
cases = " ∨ ".join(f"n ∈ Finset.Icc ({m}:ℕ) {e}" for m, e, _ in names)
lines = [f"theorem lagarias_{NAME} : ∀ n : ℕ, {LO} ≤ n → n ≤ {HI} → Lag n := by",
         "  intro n h1 h2",
         f"  have hc : {cases} := by simp only [Finset.mem_Icc]; omega"]
for _, _, nm in names[:-1]:
    lines += ["  rcases hc with hc | hc", f"  · exact {nm} n hc"]
lines += [f"  exact {names[-1][2]} n hc", "", f"#print axioms lagarias_{NAME}", ""]
open(out, "w", encoding="utf-8", newline="\n").write(head + "\n".join(body) + "\n" + "\n".join(lines))
print(out, len(blocks), "blocks", "max len", max(e - m + 1 for m, e, _ in blocks))
