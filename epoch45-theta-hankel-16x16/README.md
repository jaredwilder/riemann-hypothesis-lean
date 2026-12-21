# MathLM Theta Frontier: 16 × 16 exact moment certificate

**Status: reproducible computer-assisted finite theorem. NOT RH, NOT Lean checked, NOT neural autonomous discovery.**

This package advances the Riemann theta-kernel Stieltjes moment hierarchy from rank 12 to **rank 16**. The final certificate uses an exactly proved **23-node, degree-23 closed Newton–Cotes rule**, exact Bernstein nonpositivity for its signed order-24 Peano kernel, 3,500 adaptive panels over `[0,4]`, `n=1..6` theta terms, and strengthened rational analytic tails for the omitted terms and `x>=4`.

## Theorem

Let `I_{2k} = integral_0^infinity x^(2k) K(x) dx` with

`K(x) = sum_{n>=1} [2*pi^2*n^4*exp(9*x/4) - 3*pi*n^2*exp(5*x/4)] * exp(-pi*n^2*exp(x))`.

Set `m_{2k}=I_{2k}/4^(2k+1)`, `F(y)=sum m_{2k} y^k / ((2k)! m_0)` and `G(y)=2 F'(y)/F(y)=sum (-1)^k mu_k y^k`. Then the **16×16 unshifted and shifted Hankel matrices** `H^(s)=[mu_{i+j+s}]_{0<=i,j<16}`, for `s=0,1`, are positive definite. Exact rational pivot products yield strict bounds:

- `det H^(0) > 10^-972`
- `det H^(1) > 10^-1038`
- **32/32 leading principal minor positivity checks passed.**

The first 32 coefficients therefore have a positive 16-atom representation `mu_k=sum_{i=1}^16 w_i lambda_i^k` for `0<=k<=31`, where all `w_i,lambda_i>0`.

## One-step replay and audit (stdlib only)

```
bash reproduce16.sh
```

This regenerates 33 theta-moment enclosures `I_0` to `I_64`, tightens the two analytic tails, runs the original integer-only interval LDL verifier, checks determinant bounds, verifies overlap with the **independent 21-node moment intervals for all 33 moments**, rejects a corrupted highest moment, and compares regenerated proof intervals with the frozen archive.

For a fast audit that does not recalculate quadrature:

```
python3 audit_rank16.py rank16_23node_3500_tight171n7.json
```

## Research trajectory — failure is data

| Rank | Analytic representation | Outcome |
|---|---|---|
| 13 | 17 nodes, order 18 | Two final pivots inconclusive |
| 13 | 19 nodes, order 20 | 26/26 closed |
| 14 | 19 nodes, order 20 | Shifted final pivot inconclusive |
| 14 | 21 nodes, order 22 | 28/28 closed |
| 15 | 21 nodes, order 22 | 30/30 closed |
| 16 | 21 nodes, order 22 | Shifted final pivot inconclusive |
| 16 | 23 nodes, order 24; old tails | Shifted final pivot inconclusive |
| 16 | 23 nodes; `pi exp(4)>171`; factor 21 for `n>=7` | **32/32 closed** |

All negative and positive proof states are saved. The **neural model did not discover these transformations**. These traces provide meaningful supervised examples for later learned proof-strategy selection.

## Evidence boundaries

The determinant checker is deterministic exact integer arithmetic. The analytic majorants and Peano-kernel theorem are included as executable exact rational proofs. This does not substitute for independent review of *every analytic assumption*, an independent second implementation, or a fresh Lean kernel audit. No assertion that RH is proved or that rank 16 resolves the infinite moment hierarchy is made.
