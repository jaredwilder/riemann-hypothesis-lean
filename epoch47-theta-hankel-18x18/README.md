# Epoch 47 — Incremental exact theta-Hankel rank-18 partial certificate

**New finite result:** the 18×18 **unshifted** Hankel matrix of the Riemann Xi theta-kernel Stieltjes coefficients is positive definite. Its determinant exceeds `10^-1247` by a strict rational pivot-product inequality. Two separate arithmetic acceptance methods agree: 18/18 interval LDLT leading minors and 18/18 rows of a rational congruence/Gershgorin proof. The 18×18 **shifted** matrix remains *INCONCLUSIVE*, so no rank-18 positive-node Stieltjes theorem is claimed.

## Computational leverage

Rank 17 already has 35 certified moments I0,...,I68. Rank 18 needs only two new moments, I70 and I72. Rather than rerun all 37 high-precision integrals, we reuse all 35 rank-17 input intervals unchanged, compute I70 via a 500-panel rank-18 run and I72 separately with 1,200 panels, extend the n=1..6 integral to x=4.1 and explicitly integrate the n=7 term over [0,1/4]. All enclosures are rational with a proven degree-23 Newton-Cotes rule and analytic majorants. The final checker performs proof decisions using integers only.

## Reproduce

```
python3 replay_rank18.py
python3 replay_rank18.py --full --workers 2
```

The full replay regenerates exact 500-panel and 1,200-panel moment endpoints and compares them to archived inputs before running the two independent integer/rational proof checkers. Python standard library is sufficient for proof/replay; optional mpmath is used **only** to create untrusted integer preconditioners (a frozen integer preconditioner is included).

## Explicit research boundary

- `H18^(0)` positive definite: **CERTIFIED** conditional on the correctness of the exact analytic enclosure lemmas.
- `H18^(1)` positive definite: **NOT CERTIFIED**; final shifted pivot interval straddles zero.
- Riemann Hypothesis: **OPEN**.
- Lean kernel: **NOT EXECUTED**.
- Learned MathLM autonomous discovery: **NOT DEMONSTRATED**; the strategy used was deterministic and mathematically guided.
- An artificial sensitivity diagnostic found narrowing the first nine moment intervals 32-fold would make the final shifted LDL test pass; **those artificially narrowed intervals are not a proof**. The first practical task is to rigorously obtain tighter multi-moment enclosures or switch to a more stable proof representation.
