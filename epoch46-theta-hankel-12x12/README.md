# Epoch 46 — Riemann theta rank-12 finite exact-rational proof

**Status:** finite computer-assisted theorem, subject to independent analytic review. **Not a proof of RH or a Lean kernel proof.**

Let `Phi(u)=sum_{n≥1}(2*pi²*n^4*exp(9u)-3*pi*n²*exp(5u))*exp(-pi*n²*exp(4u))`; define its even moments `m_(2k)=integral_0^∞u^(2k)*Phi(u)du`. Put `F(y)=sum_(k≥0)m_(2k)y^k/((2k)!*m_0)` and `G(y)=2F'(y)/F(y)=sum_(k≥0)(-1)^k*mu_k*y^k`.

## Exact finite theorem

Both `H0=(mu_(i+j))_(0≤i,j<12)` and `H1=(mu_(i+j+1))_(0≤i,j<12)` are strictly positive definite, with **det H0 > 10^-527** and **det H1 > 10^-575**. The recorded interval LDL checker certifies **24/24 strictly positive leading principal minors**, and a corrupted-moment negative control is rejected.

A positive-definite pair of 12×12 shifted Hankel matrices yields a **finite positive 12-atom measure representing mu_0 through mu_23**. Nothing here proves the infinite Stieltjes moment hierarchy or RH.

## Rigorous proof mechanism

1. 17-node closed Newton-Cotes rule; exact rational monomial quadrature identities.
2. Signed 18th-derivative Peano kernel; its sign is certified by exact rational Bernstein coefficients, with dyadic subdivision. Error constant `193475323/5752328703162954841180713517056000`.
3. 3,500 adaptive quadrature panels on `x in [0,4]`; six theta terms explicitly integrated; omitted higher n bounded by a certified geometric tail.
4. A sharper `x≥4` bound uses the exact rational facts `pi*e^4>170`, `e^-1<37/100`, and `2*pi²*e^9<200000`. The tightened upper intervals use a floor subtraction, so they remain rigorous.
5. Outward rational coefficient recurrence `F*G=2F'`; independent fixed-point interval LDL and exact rational pivot-product determinant lower bounds.
6. Negative control corrupting the largest moment must fail the same certificate checker.

## Reproduce

```bash
bash reproduce.sh
```

Python standard library only. GitHub Actions workflow `theta-hankel-12x12.yml` regenerates moments from source, checks all 24 minors, and uploads a JSON proof artifact.

## Research trace and limitations

- 13-node/order-14 attempt at 6,000 panels: 10×10 closed, rank 11 inconclusive.
- 15-node/order-16 attempt at 6,000 panels: 11×11 closed, shifted rank 12 inconclusive.
- 17-node/order-18 at 2,500 panels: shifted rank 12 inconclusive.
- **17-node/order-18, 3,500 panels, strengthened analytic tail: 12×12 closed.**
- A subsequent rank-13 attempt remained inconclusive.

A separate local trainable low-rank proof-strategy policy learned from 420 checker-labelled interval perturbations. It was **not** better than a strong deterministic cost-order baseline and did **not** autonomously discover this derivation. See the chat deliverable for complete policy source, training weights, test report, and frozen rank-12 certificate.

**Audit boundary:** hosted CI replay and strict rational checker acceptance establish reproducibility against this program's analytic assumptions. The Peano and tail majorants remain code-and-math claims awaiting Lean or an additional independent proof review.