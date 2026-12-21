# Epoch 45 — Rank-9 exact-rational Riemann theta Stieltjes–Hankel certificate

**2026-10-31.** Exact-rational computer-assisted **finite** theorem. Not RH. Not Lean-kernel checked. Not autonomous neural discovery.

## Main result

Let `m_(2k) = ∫_0^∞ u^(2k) Φ(u) du`, with the Riemann Xi theta kernel

`Φ(u)=Σ_(n≥1)(2π²n⁴e^(9u)−3πn²e^(5u))e^(−πn²e^(4u))`.

Define `F(y)=Σ_(k≥0) m_(2k)y^k/((2k)!m_0)` and `G(y)=2F'(y)/F(y)=Σ_(k≥0)(−1)^k μ_k y^k`.

The exact-rational certificate proves both rank-9 Stieltjes Hankel matrices are **positive definite**:

- `det(μ_(i+j))_(0≤i,j<9) > 10^(−285)`;
- `det(μ_(i+j+1))_(0≤i,j<9) > 10^(−320)`.

**All 18 leading principal minors pass.** Finite spectral theory gives **nine distinct positive nodes and nine positive weights** representing `μ_0,...,μ_17`. This is a finite moment representation, not the infinite Stieltjes property required for RH.

## Exact replay

```bash
bash reproduce.sh
```

The standard-library Python engine integrates the first six theta-series terms using adaptive rational 13-node Newton–Cotes quadrature. It proves the sign of the degree-14 Peano kernel by exact rational Bernstein coefficients on twelve subintervals. The exact error constant is `251/1124552085136736256000`. The omitted n≥7 series and x≥4 tails are bounded analytically. Outward-rational interval LDL checks all pivots.

The frozen 6,000-panel replay took ~26 seconds on the test container. A separate fresh run reproduced identical rational moment bounds (except timing metadata). The exact audit checks the determinant thresholds, overlap with the prior 8×8 certificate, and rejection of a corrupted highest moment.

## Files

- `theta_certificate_engine.py` — parameterized rank and theta-series coverage; adaptive exact 13-node quadrature.
- `rational_core.py`, `theta_kernel.py` — rigorous interval primitives.
- `certify_hankel_fast.py` — exact interval coefficient recurrence and LDL pivot checker.
- `audit_frontier.py` — independent arithmetic gate and negative control.
- `moments_engine_rank9.json`, `hankel_engine_rank9.json`, `EXACT_AUDIT.json` — frozen proof data and audit.
- `baseline_8x8_moments.json` — independent earlier interval overlap control.
- `THEOREM_AND_PROOF.md` — complete proof structure and finite spectral corollary.
- `reproduce.sh` — full replay entrypoint.

## Evidence boundary

This establishes finite inequalities **relative to the analytic estimates and rational checker implementation**, and is independently replayable from source. It is not a Lean kernel theorem; an independent formalization and historical novelty review remain open. The model did not generate this proof autonomously.
