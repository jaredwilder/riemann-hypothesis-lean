# Derivative-free arithmetic falsifier from the prime-side resolvent

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact finite-difference identity / RH-necessary positivity condition. **Not an RH proof.**

## 1. Avoid numerical derivatives

For

\[
h(x)=\sum_k\frac1{x+\tau_k},
\]

fix a step `eta>0` and define the forward difference

\[
\Delta_\eta f(x)=f(x+\eta)-f(x).
\]

For one pole,

\[
\boxed{
\Delta_\eta^n\frac1{x+\tau}
=(-1)^n\frac{n!\eta^n}
{\prod_{j=0}^{n}(x+\tau+j\eta)}.}
\tag{1}
\]

The identity follows by induction or the standard divided-difference formula for the reciprocal function.

Summing over the zero divisor gives

\[
\boxed{
Q_{n,\eta}(x):=
\frac{(-1)^n}{n!\eta^n}\Delta_\eta^nh(x)
=
\sum_k
\frac1{\prod_{j=0}^{n}(x+\tau_k+j\eta)}.}
\tag{2}
\]

## 2. RH-necessary positivity

Under RH every transformed zero `tau_k` is positive real. For `x>0` and `eta>0`, every factor in every denominator in (2) is positive. Hence

\[
\boxed{
Q_{n,\eta}(x)>0
\qquad
(x>0,\eta>0,n>=0)
}
\tag{3}
\]

under RH.

Therefore

\[
\boxed{
Q_{n,\eta}(x)<0
\Longrightarrow
\mathrm{RH\ is\ false}.}
\tag{4}
\]

This is a finite arithmetic test: it uses only the `n+1` values

\[
h(x),h(x+\eta),\ldots,h(x+n\eta).
\]

Each sample lies in the absolutely convergent prime half-plane through

\[
\sigma_j
=\frac{1+\sqrt{1+4(x+j\eta)}}2>1.
\]

## 3. Nonreal-pair phase

For a conjugate quotient-zero pair `tau,bar tau`, define

\[
P_n(\tau)=\prod_{j=0}^{n}(x+\tau+j\eta)
=|P_n|e^{i\Theta_{n,\eta}}.
\]

Its contribution to (2) is

\[
\boxed{
2|P_n|^{-1}\cos\Theta_{n,\eta},
}
\tag{5}
\]

where

\[
\boxed{
\Theta_{n,\eta}
=\sum_{j=0}^{n}
\arg(x+\tau+j\eta).}
\tag{6}
\]

For a hypothetical `rho=1/2-d+i gamma`,

\[
\arg(x+\tau+j\eta)
=\arctan\frac{2d\gamma}
{x+j\eta+\gamma^2+1/4-d^2}.
\]

When `n eta << gamma^2`, the phase accumulation obeys

\[
\Theta_{n,\eta}
=(n+1)\theta_x
+O\!\left(\frac{d\,\eta n^2}{\gamma^3}\right),
\]

so the derivative-phase scale `n~pi gamma/(4d)` is retained by sufficiently fine finite differences.

For very large `n eta`, the phase increments decrease as the sample point moves right. This is a tunable conditioning/phase-resolution tradeoff, not a hidden equivalence.

## 4. Why this form is operationally preferable

Direct high derivatives of an arithmetic function are difficult to certify. Equation (2) replaces them with a finite linear combination of ordinary `h(x+j eta)` values.

Those values can be bounded using:

- the explicit `xi'/xi` formula;
- the absolutely convergent von Mangoldt series for `zeta'/zeta` at `sigma>1`;
- rigorous gamma/polygamma bounds;
- interval arithmetic.

The remaining numerical difficulty is cancellation from the alternating binomial coefficients in `Delta^n`, which demands increased precision. But unlike numerical differentiation, the mathematical target is an **exact finite identity**.

## 5. Peeling version

If a rigorously known set `K` of transformed zeros has been peeled, define

\[
h_K(x)=h(x)-\sum_{\tau\in K}\frac1{x+\tau}.
\]

Then the same finite-difference operator gives exactly

\[
\boxed{
Q^{K}_{n,\eta}(x)
=Q_{n,\eta}(x)
-
\sum_{\tau\in K}
\frac1{\prod_{j=0}^{n}(x+\tau+j\eta)}.
}
\tag{7}
\]

Thus known low zeros can be subtracted **after** the prime-side finite-difference evaluation, leaving a residual test aimed at the next unresolved spectral shell.

This is the concrete send-back architecture suggested by the theorem: certified prime values, exact finite differences, verified-zero subtraction, residual sign test.
