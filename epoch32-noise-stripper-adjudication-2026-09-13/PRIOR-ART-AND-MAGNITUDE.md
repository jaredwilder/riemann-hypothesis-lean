# Epoch 32 prior-art and magnitude boundary

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** targeted literature calibration; absence of a direct match is not a novelty certificate.

## 1. Weil/Bombieri is the classical parent framework

The broad statement "RH iff the Weil quadratic functional is positive" is classical. More specifically, Enrico Bombieri's 2000 memoir studies the functional variationally, its finite truncations and eigenvalues, and proves that if only finitely many zeros lie off the critical line then the number of negative eigenvalues is eventually exactly half the number of exceptional zeros.

Reference:

- Enrico Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*, Rend. Lincei Mat. Appl. 11 (2000), 183–233. EUDML: https://eudml.org/doc/252338

Consequences for Epoch 32:

- the existence of negative directions caused by off-line zeros is **not novel**;
- general spectral detection via Weil eigenvalues is **not novel**;
- the mission should not headline itself as the discovery that an off-line zero creates a negative Weil direction.

The potentially distinctive layer is narrower: the explicit quartet kernel `2(cosh(a(u-v))-1)`, its closed `sinh(au)` eigenpair, the compact finite J-Gram reduction, and the quantitative cluster-conditioning package. Targeted searches did not locate those exact formulas packaged in this way, but historical priority remains unverified.

## 2. Li sensitivity is classical

The high-order sensitivity of Li/Keiper coefficients to an off-line zero is classical. André Voros derives asymptotic dichotomies in which RH gives tempered `n log n` behavior while failure of RH produces non-tempered oscillatory behavior.

Reference:

- André Voros, *Sharpenings of Li's criterion for the Riemann Hypothesis*, arXiv:math/0506326.

Thus K56's useful contribution is engineering calibration of onset/resolution, not a new discovery that off-line zeros eventually dominate Li coefficients.

## 3. Davenport–Heilbronn is a valid rival, but the logical conclusion must be scoped

The Davenport–Heilbronn counterexample satisfies a Riemann-type functional equation yet has off-critical zeros. Balanzario and Sánchez-Ortiz report, among others,

\[
0.808517+85.699348i.
\]

Reference:

- E. P. Balanzario and J. Sánchez-Ortiz, *Zeros of the Davenport-Heilbronn counterexample*, Math. Comp. 76 (2007), 2045–2049. DOI: 10.1090/S0025-5718-07-01999-0.

Correct logical use:

> Any proposed theorem whose hypotheses are genuinely shared by Davenport–Heilbronn cannot imply an RH conclusion that Davenport–Heilbronn violates.

Overstatement to avoid:

> This does not prove that every successful zeta tail theorem must explicitly use multiplicativity/Euler product, nor that the Euler product is the logically weakest escaping structure. It only proves that some zeta-specific hypothesis absent from the Davenport–Heilbronn rival is necessary for that proof architecture.

## 4. Explicit zero counting is available for repairing the legal-energy bound

A clean modern input is:

- E. Hasanalizade, Q. Shen, P.-J. Wong, *Counting zeros of the Riemann zeta function*, Math. Comp. 91 (2022), arXiv:2107.06506.

They state

\[
\left|N(T)-\frac{T}{2\pi}\log\frac{T}{2\pi e}\right|
\le0.1038\log T+0.2573\log\log T+9.3675.
\]

This can replace the source's unresolved Trudgian transfer in a repaired weighted Gallagher bound.

## 5. Magnitude table

| result family | adjudicated magnitude |
|---|---|
| Weil positivity / negative directions from off-line zeros | classical parent theory |
| line-rigidity of additive entire null channels | exact useful generic no-go; likely elementary once stated |
| exact rank-three/sinh quartet eigenpair | clean explicit auxiliary theorem; targeted novelty search finds no direct match; priority unverified |
| finite J-Gram reduction / Schur floor | standard finite-rank/Gram linear algebra applied sharply to the quartet model |
| trace blindness | exact reusable no-go; elementary identity |
| original K7 rational deformation | invalid |
| repaired polynomial finite-analytic no-go | valid stronger generic no-go; likely publishable as a concise auxiliary observation |
| K25 unconditional stripper as filed | not closed; exact core plus missing weighted zero-count adapter |
| K52 prime-only exclusion | not prime-only and not rigorous as filed; computational positive control |
| terminal uniform cluster floor | false generically |
| no-uniform-cluster-floor theorem | real new adjudication result for this ambient family; historical novelty unverified |

## 6. Overall

Epoch 32 should be presented neither as an RH breakthrough nor as a failed run.

Its real contribution is a **local spectral mechanics and regression package**:

- exact solvable quartet geometry;
- finite-cluster reduction;
- several correct impossibility theorems;
- explicit identification of where arithmetic certification must enter;
- and, after adjudication, a proof that the run's own terminal constant-floor target is the wrong theorem.

The new research question is sharper than the one the 100-round run ended with: quantify the cluster floor as a function of zeta-compatible local complexity, then decide whether that decay can be absorbed by the prime-side exposure growth.
