# MathLM Frontier Theta: 8×8 exact Hankel certificate and automatic proof-strategy search

**2026-10-31 | Research status: finite exact-rational computer-assisted theorem.**

This package extends the Riemann theta-kernel Stieltjes hierarchy from a previous 6×6 certificate to **two 8×8 positive-definite Hankel matrices**. It also contains a **deterministic error-budget-guided strategy controller** that finds the successful certification route after two failures. It is **not** a Lean kernel proof, an RH proof, or a demonstration that a trained neural model discovered the proof.

## Main mathematical result

Let `m_(2k) = ∫_0^∞ u^(2k) Φ(u) du`, where

`Φ(u) = Σ_(n≥1) (2π²n⁴e^(9u) − 3πn²e^(5u)) e^(−πn²e^(4u))`.

Set `F(y)=Σ_(k≥0) m_(2k) y^k / ((2k)!m_0)` and `G(y)=2F'(y)/F(y)=Σ_(k≥0)(−1)^k μ_k y^k`.

The exact-rational certificate proves that **both**

- `H_8^(0) = (μ_(i+j))_(0≤i,j<8)` and
- `H_8^(1) = (μ_(i+j+1))_(0≤i,j<8)`

are positive definite. In particular,

- `det H_8^(0) > 10^(−221)`;
- `det H_8^(1) > 10^(−252)`.

All **16 leading principal minors** pass. Consequently the first **16** Stieltjes-oriented Taylor coefficients admit a **positive eight-atomic representation** `μ_k=Σ_(r=1)^8 w_r λ_r^k`, `k=0,...,15`, with `w_r>0`, `λ_r>0`, and distinct nodes. See [THEOREM_AND_PROOF.md](THEOREM_AND_PROOF.md).

## Full replay (Python standard library, four CPU cores)

```bash
python3 theta_certificate_engine.py --rank 8 --terms 6 --cells 6000 --workers 4 --output replay_moments.json
python3 certify_hankel_fast.py replay_moments.json --output replay_hankel.json
python3 audit_frontier.py replay_moments.json replay_audit.json
```

This replay takes approximately 20–30 seconds on the test container, hardware-dependent. The audit checks exact determinant thresholds, independent overlap with the previous 6×6 moment intervals, a corrupted-highest-moment rejection, and the signed Peano-kernel proof embedded in the source. The final acceptance gates use **only exact integer/rational arithmetic**. Floating-point estimates are used solely to allocate panels, never to establish inequalities.

## Automatic proof strategy search

```bash
python3 campaign.py --rank 8 --workers 4 --output campaign.json
```

The deterministic controller makes these choices from failed proof obligations and the ratio of analytic-tail uncertainty to quadrature uncertainty:

| Round | Theta terms | Panels | Positive minor gates | Next move |
|---|---:|---:|---:|---|
| 1 | 3 | 3,000 | 12/16 | Include theta terms 4–6 |
| 2 | 6 | 3,000 | 15/16 | Double adaptive panels |
| 3 | 6 | 6,000 | **16/16** | Stop, certificate closed |

This is a **working deterministic strategy policy**, not a trained LLM. The trace in `campaign_rank8.json` is candidate MathLM strategy-training data. It is deliberately not labeled `KERNEL_CHECKED`.

## What actually changed mathematically

1. **Tail-budget repair.** The prior n≥4 theta tail uncertainty was ~3×10⁻²⁰ for the zeroth moment and dominated the highest Hankel pivots. Explicitly integrating n=1,...,6 and bounding n≥7 removed that obstruction.
2. **Signed Peano-kernel certificate.** The 11-node closed Newton–Cotes rule is exact through degree 11. Exact Bernstein-coefficient checks on its ten subintervals prove that its order-12 Peano kernel has a fixed sign. The rigorous panel error is at most `h^13 × (26927 / 65383718400000000000) × sup|f^(12)|`.
3. **Adaptive panel placement.** The controller distributes panels across sixteen rational subintervals according to a floating-point *heuristic* estimate of the derivative envelope; every resulting panel is then independently enclosed by rational arithmetic.
4. **High-precision interval LDL.** Exact interval operations certify all leading pivots. The determinant lower bound for the shifted 8×8 matrix is recovered as an exact rational product of pivot lowers, avoiding fixed-point underflow.
5. **Finite spectral construction.** Positivity of both Hankel matrices implies a positive, simple-spectrum self-adjoint multiplication operator, yielding eight positive nodes and weights for the first sixteen coefficients.

## Files

- `rational_core.py`: rigorous rational π and exponential enclosures.
- `theta_kernel.py`: rigorous theta integrand interval.
- `theta_certificate_engine.py`: parameterized rank/terms, adaptive 11-node quadrature, analytic tails.
- `certify_hankel_fast.py`: rational interval coefficient recurrence and LDL checks.
- `audit_frontier.py`: independent exact arithmetic gate and negative control.
- `campaign.py`: deterministic multi-round proof strategy controller.
- `moments_engine_rank8.json`, `hankel_engine_rank8.json`: frozen proof data.
- `EXACT_AUDIT.json`, `campaign_rank8.json`: audit and strategy receipts.
- `baseline_6x6_moments.json`: independent earlier moment enclosure for overlap comparison.
- `reproduce.sh`: full replay entrypoint.

## Evidence boundaries

- The theorem is **finite** and cannot establish the infinite Stieltjes property or RH.
- The source code is a mathematical argument plus executable rational checker, **not** Lean's kernel.
- The `audit_frontier.py` gate checks supplied enclosures and their consequences; to independently establish the integrals, **rerun `theta_certificate_engine.py`** from source.
- The automatic strategy controller uses hand-written, transparent heuristics. No model weights were trained in this package.
- Historical priority and novelty have not been established. This package extends the specific inspected private research snapshot, not the state of the entire literature.
