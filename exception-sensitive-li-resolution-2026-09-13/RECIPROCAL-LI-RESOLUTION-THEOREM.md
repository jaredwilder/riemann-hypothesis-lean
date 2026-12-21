# Reciprocal-spectrum amplification law for one hypothetical off-line zero

**Author:** Jared Wilder  
**Date:** 2026-09-13  
**Status:** exact algebraic theorem plus asymptotic sensitivity interpretation. The underlying Li/Keiper criterion is classical; no novelty claim is made for it.

## 1. Möbius coordinate

For a nontrivial zero `rho`, define

\[
z_\rho=1-\frac1\rho=\frac{\rho-1}{\rho}.
\]

The estate previously recorded

\[
\Re\rho=1/2\iff |z_\rho|=1,
\]

and the functional equation acts by inversion:

\[
z_{1-\rho}=z_\rho^{-1}.
\]

Let a hypothetical off-line zero on the left half of the strip be

\[
\rho=\frac12-d+i\gamma,
\qquad 0<d<\frac12.
\]

Put

\[
A=\gamma^2+(1/2-d)^2,
\qquad
B=\gamma^2+(1/2+d)^2.
\]

Then `B-A=2d`.

## 2. Exact transformed modulus

Directly,

\[
|z_\rho|^2
=\frac{|\rho-1|^2}{|\rho|^2}
=\frac{\gamma^2+(1/2+d)^2}
{\gamma^2+(1/2-d)^2}.
\]

Therefore, writing `R=|z_rho|`,

\[
\boxed{R^2=\frac BA=1+\frac{2d}{A}>1.}
\tag{1}
\]

The reflected zero has transformed modulus `R^{-1}`.

## 3. Exact logarithmic sensitivity bounds

For `x>=0`,

\[
\frac{x}{1+x}\le\log(1+x)\le x.
\]

Apply this with `x=2d/A`. Since `B=A+2d`,

\[
\frac{2d}{B}
\le
\log\frac BA
\le
\frac{2d}{A}.
\]

Because `log R=(1/2)log(B/A)`,

\[
\boxed{
\frac dB\le\log R\le\frac dA.
}
\tag{2}
\]

Define the e-fold order

\[
n_e=\frac1{\log R}.
\]

Then

\[
\boxed{
\frac Ad\le n_e\le\frac Bd.
}
\tag{3}
\]

For fixed `d` and large `gamma`,

\[
\boxed{
n_e=\frac{\gamma^2}{d}+O_d(1).}
\tag{4}
\]

So a single high off-line zero is logically amplified by the coordinate, but only on a quadratic-in-height order scale.

## 4. Reciprocal-moment weight suppression

The estate's absolutely convergent power-moment criterion uses

\[
w_\rho=\frac1{|\rho(1-\rho)|^2}.
\]

For the above `rho`,

\[
|\rho(1-\rho)|^2=AB,
\]

hence

\[
\boxed{w_\rho=(AB)^{-1}.}
\tag{5}
\]

The absolute size of the amplified contribution is

\[
w_\rho R^n.
\]

Define the unit-amplitude order by

\[
w_\rho R^{n_{\rm unit}}=1.
\]

Then exactly

\[
\boxed{
n_{\rm unit}=\frac{\log(AB)}{\log R}.}
\tag{6}
\]

Combining (2) and (6),

\[
\boxed{
\frac{A\log(AB)}d
\le n_{\rm unit}\le
\frac{B\log(AB)}d.
}
\tag{7}
\]

Since `AB=gamma^4(1+O_d(gamma^{-2}))`,

\[
\boxed{
n_{\rm unit}\sim\frac{4\gamma^2\log\gamma}{d}.}
\tag{8}
\]

This is an intrinsic signal-amplification scale, not a theorem that the full global moment sequence violates its RH bound at precisely this order. Other zeros and phases can delay or advance the actual first violation.

## 5. Li quartet envelope

The Keiper–Li coefficient uses the same power `z_rho^n`. For the functional/conjugation quartet, write

\[
z_\rho=Re^{i\theta}.
\]

The quartet power sum is

\[
z^n+\bar z^n+z^{-n}+\bar z^{-n}
=2(R^n+R^{-n})\cos(n\theta).
\]

Hence its Li-type quartet contribution has the form

\[
\boxed{
4-2(R^n+R^{-n})\cos(n\theta).
}
\tag{9}
\]

The phase makes the sign oscillatory, but the envelope grows like `R^n`. Thus one off-line pair is **asymptotically exception-sensitive** even when its density is zero.

Classical analyses of Li coefficients already show non-tempered oscillatory behavior when RH fails. Equation (2) supplies the local height/displacement conversion relevant to the estate's computational-resolution question.

## 6. Calibration

For illustration only, not as unverified-zero claims:

- `gamma=14.134725`, `d=0.25`: `n_e≈800`, `n_unit≈8.48e3`;
- same height, `d=0.10`: `n_e≈2.00e3`, `n_unit≈2.12e4`;
- `gamma=100`, `d=0.10`: `n_e≈1.00e5`, `n_unit≈1.84e6`;
- `gamma=1000`, `d=0.10`: `n_e≈1.00e7`, `n_unit≈2.76e8`.

These numbers expose why low-order positivity checks are a poor support probe for sparse high exceptions even though the all-order criterion is logically equivalent to RH.

## 7. Design target extracted from the theorem

The estate now has two sharply different information regimes:

- zero-density / tomography concentration: excellent mass control, blind to finitely many exceptions;
- reciprocal/Li power amplification: exception-sensitive, but with `gamma^2/d` resolution delay and additional weight cost in the absolutely convergent moment version.

A materially stronger route would combine the advantages: **single-exception sensitivity with subquadratic height cost or an arithmetic rigidity theorem that avoids power-order amplification entirely.**
