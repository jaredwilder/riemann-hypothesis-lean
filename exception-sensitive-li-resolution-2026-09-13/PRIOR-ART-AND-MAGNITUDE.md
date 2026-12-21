# Prior-art and magnitude boundary — reciprocal/Li resolution law

**Date:** 2026-09-13

## Classical boundary

The following are classical and are not claimed as new:

- Li's criterion and the Keiper–Li coefficients;
- the Möbius transform `z_rho=1-1/rho` mapping the critical line to the unit circle;
- the fact that if RH is false, Li coefficients acquire non-tempered oscillatory large-order behavior;
- power-sum / spectral-radius amplification of a point with modulus greater than one.

Relevant literature includes André Voros, *Sharpenings of Li's criterion for the Riemann Hypothesis* (2005), which gives exact/asymptotic Li formulae and describes the non-RH asymptotic regime, and later work on explicit/discretized Keiper–Li tests.

## Estate contribution recorded here

The contribution of this packet is the exact **height/displacement resolution accounting** needed by the post-export mining program:

\[
\frac d{\gamma^2+(1/2+d)^2}
\le
\log|1-1/\rho|
\le
\frac d{\gamma^2+(1/2-d)^2},
\]

for `rho=1/2-d+i gamma`, yielding the e-fold law

\[
n_e\sim\gamma^2/d.
\]

For the estate's absolutely convergent weighted reciprocal moments, the exact weight identity

\[
w_\rho=1/(AB)
\]

adds the unit-amplitude scale

\[
n_{unit}=\frac{\log(AB)}{\log R}
\sim\frac{4\gamma^2\log\gamma}{d}.
\]

This is published as an **estate calibration / synthesis**, not as a historical claim that no one has written related sensitivity estimates before.

## Magnitude

The result supplies the first quantitative bridge between two observations that previously sat separately in the estate:

1. all-order reciprocal/Li criteria are logically sensitive to a single exceptional zero;
2. low-order finite tests showed no support information.

The resolution theorem explains both at once. A sparse high exception is eventually amplified, but the natural order scale is quadratic in height before weight suppression.

That makes the next design target precise: retain single-exception sensitivity while improving the `gamma^2/d` resolution cost, or bypass power-order amplification with a rigidity/inertia mechanism.
