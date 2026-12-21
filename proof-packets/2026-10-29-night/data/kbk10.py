"""KBK rapid --rounds 10, RH close: every criterion in the RH criteria web (RM16) on real numbers."""
import math
import time

import numpy as np

T0 = time.time()
GAMMA = 0.5772156649015329
EG = math.exp(GAMMA)


def say(*a):
    print(*a, flush=True)


# ---------- round 1: the instrument (one sieve, every arithmetic function) ----------
N = 10**7
s = np.ones(N + 1, dtype=bool)
s[:2] = False
for p in range(2, int(N**0.5) + 1):
    if s[p]:
        s[p * p::p] = False
P = np.nonzero(s)[0]
lam = np.zeros(N + 1)
for p in P:
    lp = math.log(p)
    q = int(p)
    while q <= N:
        lam[q] = lp
        q *= int(p)
psi = np.cumsum(lam)
x = np.arange(N + 1, dtype=float)
say(f"R1 instrument: primes<=1e7 = {len(P)} ({time.time()-T0:.1f}s)")

# ---------- round 2: psi one-sided bounds (RM14b/RM14d routes) ----------
m = x >= 2
up = (psi[m] - x[m]) / np.sqrt(x[m])
say(f"R2 psi: max (psi-x)/sqrt x = {up.max():.4f} at {int(x[m][up.argmax()])}; "
    f"max (x-psi)/sqrt x = {(-up).max():.4f} at {int(x[m][(-up).argmax()])}")
# sign changes of psi - x
sg = np.sign(psi[m] - x[m])
sg = sg[sg != 0]
say(f"R2 psi-x sign changes up to 1e7: {int((np.diff(sg) != 0).sum())}")

# ---------- round 3: theta route (RM15b) ----------
th = np.cumsum(np.where(s, np.log(np.maximum(x, 1)), 0.0))
td = (x[m] - th[m]) / np.sqrt(x[m])
say(f"R3 theta: (x-theta)/sqrt x in [{td.min():.4f}, {td.max():.4f}]; theta<x at {100*(td>0).mean():.4f}% of x in [2,1e7]")

# ---------- round 4: Nicolas (prime product) ----------
Pf = P.astype(float)
lp_prod = np.cumsum(-np.log1p(-1.0 / Pf))
thp = np.cumsum(np.log(Pf))
mm = Pf >= 3
f = np.exp(lp_prod[mm]) / (EG * np.log(thp[mm]))
say(f"R4 Nicolas: f>1 at {int((f>1).sum())}/{len(f)} primes in [3,1e7], min f = {f.min():.7f} at p={int(Pf[mm][f.argmin()])}")

# ---------- round 5: Mobius / Mertens function |M(n)| vs sqrt(n) ----------
M2 = 10**7
mu = np.ones(M2 + 1, dtype=np.int8)
mu[0] = 0
for p in P[P <= M2]:
    mu[::p] *= -1
    pp = int(p) * int(p)
    if pp <= M2:
        mu[::pp] = 0
M = np.cumsum(mu.astype(np.int64))
r = np.abs(M[1:]) / np.sqrt(np.arange(1, M2 + 1))
say(f"R5 Mertens M(n): max |M(n)|/sqrt n = {r.max():.4f} at n={int(r.argmax()+1)} (n<=1e7)")

# ---------- round 6: Robin and Lagarias (sigma) ----------
NS = 2 * 10**6
sig = np.zeros(NS + 1)
for d in range(1, NS + 1):
    sig[d::d] += d
n = np.arange(5041, NS + 1, dtype=float)
robin = sig[5041:] / (EG * n * np.log(np.log(n)))
say(f"R6 Robin: sigma(n)/(e^g n loglog n) max = {robin.max():.6f} at n={int(n[robin.argmax()])} over [5041,2e6]; violations {int((robin>=1).sum())}")
nn = np.arange(1, NS + 1, dtype=float)
H = np.cumsum(1.0 / nn)
lag = sig[1:] / (H + np.exp(H) * np.log(H))
lag[0] = sig[1] / (1.0 + math.e * 0.0 + 1e-300) if False else lag[0]
say(f"R6 Lagarias: sigma/(H+e^H log H) max over n in [2,2e6] = {lag[1:].max():.6f} at n={int(lag[1:].argmax()+2)}; violations {int((lag[1:]>1).sum())}")

# ---------- round 7: pi(x) vs li(x) ----------
pix = np.cumsum(s.astype(np.int64))
xs = np.unique(np.logspace(1, 7, 400).astype(int))
try:
    import mpmath
    li = np.array([float(mpmath.li(int(v))) for v in xs])
    gap = (li - pix[xs])
    say(f"R7 pi vs li: li(x) - pi(x) > 0 at {int((gap>0).sum())}/{len(xs)} sampled x <= 1e7; min (li-pi)/(sqrt x/log x) = {(gap/(np.sqrt(xs)/np.log(xs))).min():.4f}")
except Exception as e:  # noqa: BLE001
    say("R7 pi vs li: mpmath unavailable", e)

# ---------- round 8: zeta zeros on the critical line (mpmath) ----------
try:
    import mpmath
    mpmath.mp.dps = 20
    K = 60
    zs = [mpmath.zetazero(k) for k in range(1, K + 1)]
    off = max(abs(float(z.real) - 0.5) for z in zs)
    vals = max(abs(complex(mpmath.zeta(z))) for z in zs)
    say(f"R8 zeros: first {K} nontrivial zeros, max |Re-1/2| = {off:.2e}, max |zeta(rho)| = {vals:.2e}, gamma_{K} = {float(zs[-1].imag):.4f}")
    nz = int(mpmath.nzeros(100))
    say(f"R8 N(100) = {nz} (count of zeros with 0<Im<=100, all on the line by Gram/Turing in mpmath)")
except Exception as e:  # noqa: BLE001
    say("R8 zeros: mpmath error", e)

# ---------- round 9: the knife edge, measured ----------
for th_ in (0.40, 0.45, 0.49, 0.51, 0.55):
    rr = (psi[m] - x[m]) / x[m] ** th_
    say(f"R9 exponent {th_}: max (psi-x)/x^theta = {rr.max():.4f}, last-decade max = {rr[-9_000_000:].max():.4f}")

# ---------- round 10: positive / negative controls on the instrument ----------
say(f"R10 controls: psi(100) = {psi[100]:.4f} (known 94.0453), pi(1e7) = {int(pix[N])} (known 664579), "
    f"M(1e6) = {int(M[10**6])} (known 212), sigma(5040)/(e^g 5040 loglog 5040) = {sig[5040]/(EG*5040*math.log(math.log(5040))):.6f} (known >1: 5040 violates Robin)")
say(f"done in {time.time()-T0:.1f}s")
